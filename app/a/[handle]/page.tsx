import { getSupporters } from "@/lib/supporters";
import type { Metadata } from "next";
import { notFound, redirect } from "next/navigation";
import ProfileView from "@/components/ProfileView";
import type { ProfileQuery } from "@/lib/profileHistory";
import { getProfile, getLeaderboard2, getSolved, getSteps } from "@/lib/db";
import { socialLinks } from "@/lib/auth";
import { profileRedirect } from "@/lib/handle";
import { segment } from "@/lib/params";
import { submissionsOf, type Submission } from "@/lib/submissions";

export const revalidate = 300;
type Props = {
  params: Promise<{ handle: string }>;
  searchParams: Promise<ProfileQuery>;
};

const HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;

export async function generateMetadata({ params, searchParams }: Props): Promise<Metadata> {
  const h = segment((await params).handle);
  if (!HANDLE.test(h)) return {};
  // Further pages of a profile's lists (?proofs=, ?activity=) are not indexed; canonical: the profile itself.
  const q = await searchParams;
  return {
    title: `@${h}`, description: `@${h} on Left to Solve: rank, points, every problem taken and every proof checked by Lean.`,
    ...(q.proofs !== undefined || q.activity !== undefined ? { robots: { index: false, follow: true } } : {}),
  };
}

export default async function Person({ params, searchParams }: Props) {
  const h = segment((await params).handle);
  if (!HANDLE.test(h)) notFound();
  // getSolved and getSteps are the shared site-wide reads (one cached copy), used for the badges and the charts.
  // socialLinks: the X and LinkedIn accounts verified by whoever linked this GitHub handle (lib/auth.ts; nothing while login is off).
  const [p, board, supporters, records, steps, social] = await Promise.all([getProfile(h), getLeaderboard2(), getSupporters(), getSolved(), getSteps(), socialLinks(h)]);
  const pages = await searchParams;
  // The desk's profile is looked up as spelled: /a/abelcz had nothing for AbelCz (#173493). An empty page whose handle
  // the board knows in another case goes to the board's spelling, with its query (?proofs=, ?activity=).
  const to = profileRedirect(h, p, board.map((r) => r.handle));
  if (to) {
    const q = new URLSearchParams();
    for (const [k, v] of Object.entries(pages)) for (const x of [v ?? []].flat()) q.append(k, x);
    const qs = q.toString();
    redirect(`/a/${encodeURIComponent(to)}${qs ? `?${qs}` : ""}`);
  }
  const subs = await submissionsOf(h, p, "profile").catch(() => ({ items: [] as Submission[], list: null, now: null, ledgerAvailable: false }));
  return (
    <ProfileView h={h} p={p} board={board} records={records} stepParent={new Map(steps.map((s) => [s.id, s.parent]))}
      supporter={supporters.get(h.toLowerCase())} subs={subs} pages={pages} social={social} />
  );
}
