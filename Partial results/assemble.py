"""Run with the TSP project's Python environment after compiling the LaTeX manuscripts."""
from pathlib import Path
import pymupdf as pdf

out = Path(__file__).resolve().parent
root = out.parent
tsp = next(root.glob("*Traveling*")) / "output/pdf"
hoff = next(root.glob("Hoffmann*")) / "output/pdf/removable.pdf"
snark = next(root.glob("Ulrigg*")) / "work/draft/main.pdf"


def paper(name, subject, title, sections, parts):
    doc = pdf.open()
    page = doc.new_page(width=612, height=792)
    ink = (0.07, 0.17, 0.25)
    teal = (0.0, 0.38, 0.39)
    def label(y, s, size=10):
        page.insert_text((54, y), s, fontsize=size, fontname="hebo", color=teal)
    label(55, subject.upper())
    page.draw_line((54, 68), (558, 68), color=teal, width=1.2)
    page.insert_text((54, 109), title, fontname="tibo", fontsize=26, color=ink)
    for y, (heading, body) in zip([158, 294, 430, 566], sections):
        label(y, heading, 13)
        room = page.insert_textbox((54, y+9, 558, y+132), body, fontname="tiro",
                                   fontsize=12.4, lineheight=1.23, color=ink)
        assert room >= 0, (heading, room)
    page.draw_line((54, 702), (558, 702), color=teal, width=.6)
    label(728, "CONTENTS     /     Select a paper below. Page numbers restart in each manuscript.", 9)
    toc = [[1, title, 1]]
    count = 0
    for j, (part, path) in enumerate(parts):
        src = pdf.open(path)
        offset = len(doc)
        doc.insert_pdf(src, links=False)
        toc.append([1, part, offset+1])
        toc.extend([lvl+1, text, n+offset] for lvl, text, n in src.get_toc())
        page = doc[0]
        y = 748 + 17*j
        label(y, f"{part}   /   {len(src)} pages", 10)
        page.insert_link(dict(kind=1, page=offset, to=pdf.Point(0,0),
                              **{"from":pdf.Rect(54,y-12,558,y+3)}))
        # Resolve TeX destinations before combining independently numbered papers.
        names = src.resolve_names()
        for p in src:
            for link in p.get_links():
                if link["kind"] == pdf.LINK_NAMED:
                    dest = names[link["nameddest"]]
                    n = dest["page"]
                    top = src[n].rect.height - dest["to"][1]
                    link.update(kind=1, page=n+offset, to=pdf.Point(0,max(0,top-12)))
                else:
                    assert link["kind"] == pdf.LINK_URI
                doc[p.number+offset].insert_link(link)
                count += 1
    doc.set_toc(toc)
    doc.set_metadata({"title":title,"subject":subject})
    file = out / (name+".pdf")
    doc.save(file, garbage=3, deflate=True)
    check = pdf.open(file)
    links = [l for p in check for l in p.get_links()]
    assert len(links) == count+len(parts)
    assert all(0 <= l['page'] < len(check) for l in links if l['kind']==1)
    assert all(p.get_text().strip() for p in check)
    print(file.name, len(check), len(links))


paper("Removable-edges", "Cubic graphs    /    Hoffmann-Ostenhof", "Removable edges and the girth bound", [
    ("How small can a counterexample be?",
     "Deleting a removable edge preserves a nowhere-zero 4-flow. In a cubic graph admitting such a flow, every circuit of length at most thirteen contains at least two removable edges if its length is even and at least three if it is odd. A counterexample is therefore simple and each component has girth at least fourteen."),
    ("Counting from one edge",
     "Start at the two ends of an edge and grow away from it for six steps. Each vertex has two forward choices. A collision on one side closes a circuit of length at most twelve, and a collision across the edge closes one of length at most thirteen. The two trees thus contain 2(1 + 2 + 4 + ... + 64) = 254 distinct vertices. At girth fourteen the published cage bound raises this to 262 [de la Cruz and Pizaña]. At larger girth a depth-seven tree from one vertex already gives 382."),
    ("Three ways to find a removable edge",
     "On a Hamiltonian circuit, alternate two colors and give the complementary matching the third color. Each matching edge is then a chord of the same two-colored circuit. The paper proves the stronger cycle assertions for Hamiltonian and bipartite cubic graphs. For cubic Cayley graphs the deletion result covers every generating set whose elements all have even order and three specified classes with an odd-order generator."),
    ("Why fourteen is a boundary for the proof",
     "A switch pairs colorings of opposite sign whenever the chosen edge cannot be exposed as a chord. Through length thirteen, a strict weighted inequality contradicts the resulting cancellations. At fourteen, the 122 words in the certificate, expanded by symmetry with their multiplicities, cancel every coefficient. A strict inequality would sum to zero. Realizing those formal counts by colorings of a graph is a different question. The conjecture remains open.")
], [("Removable edges on short circuits in cubic graphs", hoff)])

paper("Genus-two", "Topological graph theory    /    Ulrigg", "The remaining torus problem", [
    ("One site suffices",
     "Ulrigg asks whether gluing snarks by his construction can produce a polyhedral embedding in orientable genus two. The planar center with two arms is excluded at every order. In the remaining case a single known arm works whenever the central patch fails the boundary test. Varying the arm cannot remove the need to decide that test."),
    ("A coloring question with four boundary edges",
     "Remove an open disk from a torus and triangulate the remaining surface simplicially with a quadrilateral rim. Color the edges with three colors so that each triangle sees all three. Must some coloring give different colors to opposite rim edges? Sections 2 and 3 explain how a failure yields the required marked central graph. The distinction between a simple triangulation and one allowing parallel edges matters here."),
    ("What a smallest failure would look like",
     "The cubic closure has minimum orientable genus two. Every cyclic cut of size four or five leaves a side with at most seven vertices. There is at most one square. If there is none, the girth is five. The exclusion of girth six and above uses a forced symmetry and local boundary tests, so it applies independently of the order reached by the catalogues."),
    ("What the finite search establishes",
     "Subject to the input catalogues, the central closure has at least 40 vertices. The arm adds at least 20 before the two-vertex reduction, giving at least 58 vertices in the assembled snark. The corresponding 58-triangle bound applies to uncolorable simple genus-two triangulations with a cycle of length at most five separating the handles. No upper bound on a smallest failure follows. The unrestricted coloring question also remains open.")
], [("A marked edge on the torus and the genus-two gluing conjecture", snark)])

paper("TSP-four-thirds", "Metric traveling salesperson problem    /    Two companion papers", "The four-thirds bound by support excess", [
    ("One theorem for two ranges",
     "Let x be a feasible point of the symmetric subtour relaxation on n cities. Write k for the number of positive edges minus n. For every nonnegative metric c there is a tour of cost at most (4/3) c·x if k is at most 9, or if k is at most 18 and every entry of 2x is integral. The number of cities is unrestricted. An optimal x in either range gives the same factor against the LP optimum."),
    ("The common proof of the cost bound",
     "Both papers construct a distribution on connected spanning even multigraphs. Each edge of value one occurs in every outcome, and the expected multiplicity of each edge e is at most (4/3) x(e). Summing the coordinate bounds against c gives the expected cost bound. Choose an outcome no more expensive than the mean, follow an Euler tour and shortcut repeated cities by the triangle inequality."),
    ("Part I    /    Why a finite calculation covers arbitrary orders",
     "A degree-two support vertex has two incident unit edges. Suppressing unit paths preserves excess. Outside the integral tour case, the reduced support has minimum degree three. The sum of degrees minus twice the order is 2k, so at most 2k vertices remain. The compulsory use of units allows the walks to lift through the suppressed paths. Exact weight and walk certificates handle the reduced cases."),
    ("Part II    /    Where half-integrality enters",
     "The degree equations give total edge weight n, so exactly 2k edges have weight one half. Contracting unit paths gives a quartic graph in the fractional case. Four-edge cuts split it into pieces that exchange parity information. The size budget restricts which large pieces can occur together, making the local certificates sufficient through k = 18. General fractional weights lack this quartic reduction. Neither argument establishes the unrestricted conjecture.")
], [("I     Sparse subtour points and compulsory walks", tsp/"sparse.pdf"),
    ("II    Connecting half-integral subtour points", tsp/"half.pdf")])

