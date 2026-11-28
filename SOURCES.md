# Sources and priority checks

Priority search completed November 28, 2026. The catalogue and literature searches returned no earlier public resolution of the eleven counted statements. This is a bounded search. An unpublished proof, an unindexed post, or a theorem stated with different terminology could predate this work.

## Primary sources

- Ermelinda DeLaViña, [*Written on the Wall II*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html). The catalogue homepage reports a November 19, 2026 update. The [November 6 printable snapshot](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf) records the numbered statements, definitions and statuses. On November 28, the rendered live catalogue marked #138, #157, #161, #162, #169, #310, #320, #321, #326, #422a and #422c open. Their comments contained only the original announcement date. The live entry for #328 already credited a November 20 counterexample.
- E. DeLaViña, R. Pepper and B. Waller, [*Graffiti.pc on the Independent-Domination Number of a Graph*](https://www.uhd.edu/documents/academics/sciences/dpw-cn2011.pdf), 2011. The paper poses Conjectures 2.3 and 2.7, proves several restricted cases, and also states Conjecture 3.1. Both 2.3 and 2.7 use independence number after deletion. The printed mathematical notation takes precedence over automatic PDF text extraction.
- For the complement bars in #161 and #328 and the catalogue's placement of the floor in #422a/c, compare the [catalogue transcription](https://github.com/Kuberwastaken/c5-k4/blob/main/data/wowii-conjectures.json) with the [source audit](https://github.com/Kuberwastaken/c5-k4/blob/main/results/transcription_audit.md). The latter documents recovery of overlines and symbol-font letters from the original HTML. The same audit independently records #138, its definitions and an unsuccessful test on a different graph. A [later search report](https://github.com/Kuberwastaken/c5-k4/blob/main/results/expansion/method_v01_barbell_cluster.md) documents unsuccessful counterexample searches for #169.

## Search record

Queries used the conjecture number with “Graffiti.pc”, “Written on the Wall II”, and “WOWII”, then the graph invariants, authors' names and the proposed construction where relevant. Searches covered the public web, mathematical papers and preprints, source repositories, and the issues and pull requests in google-deepmind/formal-conjectures. The independent-domination search distinguished the paper's numbering from the catalogue's. A published partial result or a computation on a finite collection of example graphs was checked for the scope it actually established.

| Number | Distinguishing terms used in the checks |
|---|---|
| 157 | maximum spanning-tree leaves, pendants, edges induced on a radial circle, square-root bound |
| 138 | maximum-degree vertices of a graph square, induced path, unique maximum independent set, double fork |
| 161 | local independence in the complement, clique of nonneighbors, maximum degree and spanning-tree leaves |
| 162 | simplicial vertices, clique neighborhoods, minimum local independence, spanning-tree leaves |
| 169 | maximum and minimum even-distance counts, leaf number, bipartition, parity |
| 310 | minimum transmission, sum of distances, total domination, one-third bound |
| 320 and 321 | well total dominated, maximum even count, minimum or maximum total distance, average eccentricity |
| 326 | degree-two induced edges, three times matching number, well total dominated, triangle |
| 328 | matching number in the complement, frequency of maximal four-clique incidence, well total dominated |
| 422a and 422c | independent domination, deletion of maximum or large degree vertices, Fano plane, conjectures 2.3 and 2.7 |

Two particularly similar preprints cover different numbered questions. Jonas Gebendorfer's September 2026 [independent-domination construction](https://www.researchgate.net/publication/413834650_A_Common_Counterexample_Family_for_Two_Graffitipc_Bounds_on_Independent_Domination) refutes #420b and #420c. The July 2026 [well-total-domination paper](https://www.researchgate.net/publication/411012117_Three_Well-Total-Domination_Conjectures_from_the_Written_on_the_Wall_II_List_Structural_resolutions_of_Conjectures_315_317_and_322) treats #315, #317 and #322. The [2008 paper on spanning trees and average distance](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v15i1r33) and the [2026 preprint on Conjecture 2](https://arxiv.org/abs/2607.24020) concern other local-independence bounds.

## Exclusions

- The [live catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) credits Ryan Halper with a counterexample to #328 on November 20, 2026. The earlier printable snapshot listed it as open. The different witness in this archive is excluded.
- A [July 2026 public worklog](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa) contains a full proof of #426 and a counterexample to #422b. The #426 proof matches the specialization of the argument in this project. Neither counts as a new result.
- [Issue 7235](https://github.com/google-deepmind/formal-conjectures/issues/7235) and [pull request 7303](https://github.com/google-deepmind/formal-conjectures/pull/7303) identify a prior resolution of #271.
- The programme's own [catalogue entry for #96](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf) records a reviewed proof. The independently recoverable distance-layer argument for it is excluded.

## Difficulty

The five medium selections are #161, #162, #169, #310 and #320. The five semi-noteworthy selections are #138, #321, #326 and the 2011 paper's 2.3 and 2.7. These are project assessments. #161 is the most elementary selection, reducing to the standard lower bound on the number of spanning-tree leaves in terms of maximum degree. The first three in the latter group give a counterexample to a decades-old induced-path bound, an exhaustive finite reduction, and an exact structural classification. The last two resolve questions explicitly discussed in a research paper. They share one construction. A difficulty label does not establish priority or peer review.
