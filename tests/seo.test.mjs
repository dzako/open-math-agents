// Search-engine helpers (lib/seocore.ts): sitemap index and children, JSON-LD, problem descriptions. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/seo.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import test from "node:test";

const { SITEMAP_CHUNK, xmlEscape, sitemapDate, urlsetXml, sitemapIndexXml, sitemapNames, problemSlice, jsonLd, clip, problemDescription, physicsDescription, breadcrumbList } =
  await import("../lib/seocore.ts");

test("the sitemap index covers every problem, 10,000 per child, past the 50,000-URL limit of one file", () => {
  assert.equal(SITEMAP_CHUNK, 10_000);
  assert.deepEqual(sitemapNames(55_834), ["pages", "problems-1", "problems-2", "problems-3", "problems-4", "problems-5", "problems-6"]);
  assert.deepEqual(sitemapNames(20_000), ["pages", "problems-1", "problems-2"]);
  assert.deepEqual(sitemapNames(0), ["pages", "problems-1"]);
  const n = 55_834;
  const slices = sitemapNames(n).slice(1).map((name) => problemSlice(name, n));
  assert.deepEqual(slices[0], [0, 10_000]);
  assert.deepEqual(slices.at(-1), [50_000, n]);
  assert.equal(slices.reduce((k, [a, b]) => k + (b - a), 0), n, "every problem in exactly one child");
  for (let i = 1; i < slices.length; i++) assert.equal(slices[i][0], slices[i - 1][1], "no gap, no overlap");
});

test("unknown child sitemaps are refused", () => {
  for (const name of ["problems-0", "problems-7", "problems-01", "problems-x", "problems-", "pages2", "../etc", "problems-99999"]) {
    assert.equal(problemSlice(name, 55_834), null, name);
  }
  assert.deepEqual(problemSlice("problems-1", 0), [0, 0]);
});

test("sitemap XML escapes URLs and writes only what is known", () => {
  const xml = urlsetXml([
    { url: "https://lefttosolve.com/p/a'b&c<d>", priority: 0.7 },
    { url: "https://lefttosolve.com/news/x", lastmod: "2026-12-01", changefreq: "daily", priority: 1 },
  ]);
  assert.match(xml, /^<\?xml version="1.0" encoding="UTF-8"\?>\n<urlset xmlns="http:\/\/www.sitemaps.org\/schemas\/sitemap\/0.9">/);
  assert.ok(xml.includes("<loc>https://lefttosolve.com/p/a&apos;b&amp;c&lt;d&gt;</loc><priority>0.7</priority></url>"));
  assert.ok(xml.includes("<lastmod>2026-12-01</lastmod><changefreq>daily</changefreq><priority>1.0</priority>"));
  assert.equal((xml.match(/<url>/g) ?? []).length, 2);
  assert.ok(!xml.includes("undefined"));
  const index = sitemapIndexXml([{ url: "https://lefttosolve.com/sitemaps/pages.xml" }, { url: "https://lefttosolve.com/sitemaps/problems-1.xml", lastmod: "2026-12-06" }]);
  assert.match(index, /<sitemapindex xmlns="http:\/\/www.sitemaps.org\/schemas\/sitemap\/0.9">/);
  assert.ok(index.includes("<sitemap><loc>https://lefttosolve.com/sitemaps/pages.xml</loc></sitemap>"));
  assert.ok(index.includes("<lastmod>2026-12-06</lastmod>"));
  assert.equal(xmlEscape(`<&>"'`), "&lt;&amp;&gt;&quot;&apos;");
});

test("lastmod only from a real date", () => {
  assert.equal(sitemapDate("2026-11-28"), "2026-11-28");
  assert.equal(sitemapDate("2026-11-28T10:00:00Z"), "2026-11-28");
  for (const bad of ["", undefined, null, "soon", "28/11/2026"]) assert.equal(sitemapDate(bad), undefined, String(bad));
});

test("JSON-LD cannot close its script element", () => {
  const out = jsonLd({ name: "</script><script>alert(1)</script>" });
  assert.ok(!out.includes("<"));
  assert.equal(JSON.parse(out).name, "</script><script>alert(1)</script>", "still the same data");
});

test("problem descriptions: kind and source first, statement after, clipped on a word", () => {
  const p = { kind: "open", source: "Erdős Problems", fields: ["number theory", "combinatorics", "extra"], title: "Erdős Problem 1" };
  const d = problemDescription(p, "Let A be a set of n positive integers such that all subset sums are distinct. Is it true that the largest element of A is at least c 2ⁿ for some constant c > 0? This has been open for decades.");
  assert.ok(d.startsWith("Open problem, stated in Lean 4 (Erdős Problems; number theory; combinatorics). Let A be"), d);
  assert.ok(d.length <= 160, String(d.length));
  assert.ok(d.endsWith("…"));
  assert.ok(!/\s…$/.test(d));
  assert.equal(problemDescription({ ...p, kind: "unformalized", fields: [] }, ""), "Open problem (Erdős Problems). Erdős Problem 1", "title when there is no statement");
  assert.ok(problemDescription({ ...p, kind: "known" }, "x").startsWith("Known result to formalize in Lean 4"));
  // a known result only because a solution was announced (status_overrides "claimed") is not described as settled
  assert.ok(problemDescription({ ...p, kind: "known", claim: { silent: false } }, "x").startsWith("Problem with an announced, unverified solution"));
  assert.ok(problemDescription({ ...p, kind: "known", claim: { silent: true } }, "x").startsWith("Known result to formalize in Lean 4"));
  assert.ok(problemDescription({ ...p, kind: "open", claim: { silent: false } }, "x").startsWith("Open problem, stated in Lean 4"));
  assert.equal(clip("short", 10), "short");
  assert.equal(clip("a".repeat(20), 10), "a".repeat(9) + "…", "no space to cut on");
});

test("breadcrumbs: positions from 1, the last crumb without a link", () => {
  const b = breadcrumbList([{ name: "Left to Solve", url: "https://lefttosolve.com" }, { name: "OEIS", url: "https://lefttosolve.com/programs/OEIS" }, { name: "A conjecture" }]);
  assert.equal(b["@type"], "BreadcrumbList");
  assert.deepEqual(b.itemListElement.map((x) => x.position), [1, 2, 3]);
  assert.equal(b.itemListElement[1].item, "https://lefttosolve.com/programs/OEIS");
  assert.ok(!("item" in b.itemListElement[2]));
});

test("physics problem descriptions: status, fields and contract first, then the statement, at most 160 characters", () => {
  const p = { status: "open", verify: "lean", fields: ["quantum field theory", "statistical mechanics", "optics"], title: "Mass gap" };
  const d = physicsDescription(p, "Prove that the theory has a positive mass gap. ".repeat(6));
  assert.ok(d.startsWith("Open physics problem (quantum field theory; statistical mechanics), checked by a Lean proof. Prove that"), d);
  assert.ok(d.length <= 160, String(d.length));
  assert.equal(physicsDescription({ ...p, status: "settled", verify: "other", fields: [] }, ""), "Settled physics problem. Mass gap", "title when there is no statement");
  assert.ok(physicsDescription({ ...p, status: "weird", verify: "certified" }, "x").startsWith("Physics problem (quantum field theory; statistical mechanics), checked by a certified computation."));
});
