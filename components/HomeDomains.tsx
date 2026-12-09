import Link from "@/components/Link";
import { HOME_DOMAINS_CSS } from "@/lib/physics-style";

const fmt = (n: number) => n.toLocaleString("en-US");

/** Home page, design D (rendered only with NEXT_PUBLIC_PHYSICS=1): the visitor picks a domain. Mathematics shows the
 * open problems left; physics the open problems of its curated catalogue (content/physics/problems). With none yet,
 * the physics card says the section is opening instead of showing a 0. */
export default function HomeDomains({ mathOpen, physicsOpen }: { mathOpen: number; physicsOpen: number }) {
  return (
    <>
      <style dangerouslySetInnerHTML={{ __html: HOME_DOMAINS_CSS }} />
      <div className="domains">
        <Link className="domain math" href="/#problems">
          <span className="k">Mathematics</span>
          <span className="n">{fmt(mathOpen)}</span>
          <p>Open problems from Erdős to the Millennium Prize, stated in Lean 4. A proof checker decides.</p>
          <span className="go">Browse problems ↓</span>
        </Link>
        <Link className="domain phys" href="/physics">
          <span className="k">Physics · New</span>
          {physicsOpen > 0 ? (
            <>
              <span className="n">{fmt(physicsOpen)}</span>
              <p>Open problems with a verification contract: a Lean proof or a certified computation, checked online.</p>
            </>
          ) : (
            <>
              <span className="n soon">Opening soon</span>
              <p>The first problems are being added. Each comes with a verification contract: a Lean proof or a certified computation, checked online.</p>
            </>
          )}
          <span className="go">Open the physics section →</span>
        </Link>
      </div>
    </>
  );
}
