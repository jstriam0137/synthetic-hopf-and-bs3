{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.AssociahedronFive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Cubical.Data.Nat.Base
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.Data.Equality.Base as E
import Cubical.Data.Equality.Conversion as EC
open import SyntheticGeometry.BS3.BracketingPaths

-- Exactly the fourteen vertices, twenty-one directed rotations and nine
-- boundary routes of AssociahedronFive.v. Tree indices enforce adjacency.
private
  a : Tree 0 1
  a = leaf 0
  b : Tree 1 2
  b = leaf 1
  c : Tree 2 3
  c = leaf 2
  d : Tree 3 4
  d = leaf 3
  e : Tree 4 5
  e = leaf 4

v0 : Tree 0 5
v0 = a • (b • (c • (d • e)))

v1 : Tree 0 5
v1 = a • (b • ((c • d) • e))

v2 : Tree 0 5
v2 = a • ((b • c) • (d • e))

v3 : Tree 0 5
v3 = a • ((b • (c • d)) • e)

v4 : Tree 0 5
v4 = a • (((b • c) • d) • e)

v5 : Tree 0 5
v5 = (a • b) • (c • (d • e))

v6 : Tree 0 5
v6 = (a • b) • ((c • d) • e)

v7 : Tree 0 5
v7 = (a • (b • c)) • (d • e)

v8 : Tree 0 5
v8 = ((a • b) • c) • (d • e)

v9 : Tree 0 5
v9 = (a • (b • (c • d))) • e

v10 : Tree 0 5
v10 = (a • ((b • c) • d)) • e

v11 : Tree 0 5
v11 = ((a • b) • (c • d)) • e

v12 : Tree 0 5
v12 = ((a • (b • c)) • d) • e

v13 : Tree 0 5
v13 = (((a • b) • c) • d) • e

r0-5 : Route v0 v5
r0-5 = rotate a b (c • (d • e))

r0-2 : Route v0 v2
r0-2 = before a (rotate b c (d • e))

r0-1 : Route v0 v1
r0-1 = before a (before b (rotate c d e))

r1-6 : Route v1 v6
r1-6 = rotate a b ((c • d) • e)

r1-3 : Route v1 v3
r1-3 = before a (rotate b (c • d) e)

r2-7 : Route v2 v7
r2-7 = rotate a (b • c) (d • e)

r2-4 : Route v2 v4
r2-4 = before a (rotate (b • c) d e)

r3-9 : Route v3 v9
r3-9 = rotate a (b • (c • d)) e

r3-4 : Route v3 v4
r3-4 = before a (after e (rotate b c d))

r4-10 : Route v4 v10
r4-10 = rotate a ((b • c) • d) e

r5-8 : Route v5 v8
r5-8 = rotate (a • b) c (d • e)

r5-6 : Route v5 v6
r5-6 = before (a • b) (rotate c d e)

r6-11 : Route v6 v11
r6-11 = rotate (a • b) (c • d) e

r7-12 : Route v7 v12
r7-12 = rotate (a • (b • c)) d e

r7-8 : Route v7 v8
r7-8 = after (d • e) (rotate a b c)

r8-13 : Route v8 v13
r8-13 = rotate ((a • b) • c) d e

r9-11 : Route v9 v11
r9-11 = after e (rotate a b (c • d))

r9-10 : Route v9 v10
r9-10 = after e (before a (rotate b c d))

r10-12 : Route v10 v12
r10-12 = after e (rotate a (b • c) d)

r11-13 : Route v11 v13
r11-13 = after e (rotate (a • b) c d)

r12-13 : Route v12 v13
r12-13 = after e (after d (rotate a b c))

route0 : Route v0 v13
route0 = then-move r0-5 (then-move r5-8 (r8-13))

route1 : Route v0 v13
route1 = then-move r0-5 (then-move r5-6 (then-move r6-11 (r11-13)))

route2 : Route v0 v13
route2 = then-move r0-2 (then-move r2-7 (then-move r7-12 (r12-13)))

route3 : Route v0 v13
route3 = then-move r0-2 (then-move r2-7 (then-move r7-8 (r8-13)))

route4 : Route v0 v13
route4 = then-move r0-2 (then-move r2-4 (then-move r4-10 (then-move r10-12 (r12-13))))

route5 : Route v0 v13
route5 = then-move r0-1 (then-move r1-6 (then-move r6-11 (r11-13)))

route6 : Route v0 v13
route6 = then-move r0-1 (then-move r1-3 (then-move r3-9 (then-move r9-11 (r11-13))))

route7 : Route v0 v13
route7 = then-move r0-1 (then-move r1-3 (then-move r3-9 (then-move r9-10 (then-move r10-12 (r12-13)))))

route8 : Route v0 v13
route8 = then-move r0-1 (then-move r1-3 (then-move r3-4 (then-move r4-10 (then-move r10-12 (r12-13)))))

private
  variable
    ℓ : Level
    X : Type ℓ
    x0 x1 x2 x3 x4 x5 : X

module Boundary {X : Type ℓ} {x0 x1 x2 x3 x4 x5 : X}
  (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5) where

  vertices : ℕ → X
  vertices 0 = x0
  vertices 1 = x1
  vertices 2 = x2
  vertices 3 = x3
  vertices 4 = x4
  vertices _ = x5

  edge : (i : ℕ) → vertices i E.≡ vertices (suc i)
  edge 0 = p
  edge 1 = q
  edge 2 = r
  edge 3 = s
  edge 4 = t
  edge (suc (suc (suc (suc (suc i))))) = E.refl

  module R = Reading vertices edge
  left-word = R.evaluate v0
  right-word = R.evaluate v13

  Result : Type ℓ
  Result = left-word E.≡ right-word

  read : Route v0 v13 → Result
  read = R.travel

reading : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5) → Route v0 v13 → Boundary.Result p q r s t
reading = Boundary.read

-- Each face is chosen by ordinary identity induction on five composable
-- inputs. No induction is performed on a loop with both endpoints fixed.
pentagon0-3 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route0 E.≡ reading p q r s t route3
pentagon0-3 E.refl E.refl E.refl E.refl E.refl = E.refl

square3-2 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route3 E.≡ reading p q r s t route2
square3-2 E.refl E.refl E.refl E.refl E.refl = E.refl

pentagon2-4 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route2 E.≡ reading p q r s t route4
pentagon2-4 E.refl E.refl E.refl E.refl E.refl = E.refl

pentagon4-8 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route4 E.≡ reading p q r s t route8
pentagon4-8 E.refl E.refl E.refl E.refl E.refl = E.refl

pentagon0-1 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route0 E.≡ reading p q r s t route1
pentagon0-1 E.refl E.refl E.refl E.refl E.refl = E.refl

square1-5 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route1 E.≡ reading p q r s t route5
square1-5 E.refl E.refl E.refl E.refl E.refl = E.refl

pentagon5-6 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route5 E.≡ reading p q r s t route6
pentagon5-6 E.refl E.refl E.refl E.refl E.refl = E.refl

pentagon6-7 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route6 E.≡ reading p q r s t route7
pentagon6-7 E.refl E.refl E.refl E.refl E.refl = E.refl

square7-8 : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route7 E.≡ reading p q r s t route8
square7-8 E.refl E.refl E.refl E.refl E.refl = E.refl

four-faces : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route0 E.≡ reading p q r s t route8
four-faces p q r s t =
  ((pentagon0-3 p q r s t E.∙ square3-2 p q r s t) E.∙ pentagon2-4 p q r s t)
    E.∙ pentagon4-8 p q r s t

five-faces : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → reading p q r s t route0 E.≡ reading p q r s t route8
five-faces p q r s t =
  (((pentagon0-1 p q r s t E.∙ square1-5 p q r s t) E.∙ pentagon5-6 p q r s t)
    E.∙ pentagon6-7 p q r s t) E.∙ square7-8 p q r s t

associahedron : (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5)
  → four-faces p q r s t E.≡ five-faces p q r s t
associahedron E.refl E.refl E.refl E.refl E.refl = E.refl

-- The same boundary is exported as ordinary Cubical paths. Composition
-- preservation is proved explicitly at the face level, so the final
-- theorem compares the actual fourfold and fivefold composites of faces.
module CubicalBoundary {X : Type ℓ} {x0 x1 x2 x3 x4 x5 : X}
  (p : x0 E.≡ x1) (q : x1 E.≡ x2) (r : x2 E.≡ x3)
  (s : x3 E.≡ x4) (t : x4 E.≡ x5) where

  module B = Boundary p q r s t
  read-as-path : B.Result → EC.eqToPath B.left-word ≡ EC.eqToPath B.right-word
  read-as-path a = cong EC.eqToPath (EC.eqToPath a)

  read-route : Route v0 v13 → EC.eqToPath B.left-word ≡ EC.eqToPath B.right-word
  read-route a = read-as-path (B.read a)

  face : {a b : B.Result} → a E.≡ b → read-as-path a ≡ read-as-path b
  face h = cong read-as-path (EC.eqToPath h)

  face-comp : {a b c : B.Result} (f : a E.≡ b) (g : b E.≡ c)
    → face (f E.∙ g) ≡ face f ∙ face g
  face-comp f g = cong (cong read-as-path) (identity-comp-path f g)
    ∙ congFunct read-as-path (EC.eqToPath f) (EC.eqToPath g)

  four-faces-path : read-route route0 ≡ read-route route8
  four-faces-path =
    ((face (pentagon0-3 p q r s t) ∙ face (square3-2 p q r s t))
      ∙ face (pentagon2-4 p q r s t)) ∙ face (pentagon4-8 p q r s t)

  five-faces-path : read-route route0 ≡ read-route route8
  five-faces-path =
    (((face (pentagon0-1 p q r s t) ∙ face (square1-5 p q r s t))
      ∙ face (pentagon5-6 p q r s t)) ∙ face (pentagon6-7 p q r s t))
      ∙ face (square7-8 p q r s t)

  four-conversion : face (four-faces p q r s t) ≡ four-faces-path
  four-conversion =
    face-comp ((pentagon0-3 p q r s t E.∙ square3-2 p q r s t) E.∙ pentagon2-4 p q r s t)
      (pentagon4-8 p q r s t)
    ∙ cong (_∙ face (pentagon4-8 p q r s t))
      (face-comp (pentagon0-3 p q r s t E.∙ square3-2 p q r s t) (pentagon2-4 p q r s t)
      ∙ cong (_∙ face (pentagon2-4 p q r s t))
        (face-comp (pentagon0-3 p q r s t) (square3-2 p q r s t)))

  five-conversion : face (five-faces p q r s t) ≡ five-faces-path
  five-conversion =
    face-comp (((pentagon0-1 p q r s t E.∙ square1-5 p q r s t) E.∙ pentagon5-6 p q r s t)
      E.∙ pentagon6-7 p q r s t) (square7-8 p q r s t)
    ∙ cong (_∙ face (square7-8 p q r s t))
      (face-comp ((pentagon0-1 p q r s t E.∙ square1-5 p q r s t) E.∙ pentagon5-6 p q r s t)
        (pentagon6-7 p q r s t)
      ∙ cong (_∙ face (pentagon6-7 p q r s t))
        (face-comp (pentagon0-1 p q r s t E.∙ square1-5 p q r s t) (pentagon5-6 p q r s t)
        ∙ cong (_∙ face (pentagon5-6 p q r s t))
          (face-comp (pentagon0-1 p q r s t) (square1-5 p q r s t))))

  associahedron-path : four-faces-path ≡ five-faces-path
  associahedron-path = sym four-conversion
    ∙ cong face (EC.eqToPath (associahedron p q r s t)) ∙ five-conversion

-- Public application to five ordinary Cubical paths. The input identities
-- are obtained through the proved Path/identity equivalence.
module CubicalInput {X : Type ℓ} {x0 x1 x2 x3 x4 x5 : X}
  (p : x0 ≡ x1) (q : x1 ≡ x2) (r : x2 ≡ x3)
  (s : x3 ≡ x4) (t : x4 ≡ x5) where
  module Converted = CubicalBoundary (EC.pathToEq p) (EC.pathToEq q) (EC.pathToEq r)
    (EC.pathToEq s) (EC.pathToEq t)
  open Converted public using (read-route; face; four-faces-path; five-faces-path; associahedron-path)

  input-readback0 : EC.eqToPath (EC.pathToEq p) ≡ p
  input-readback0 = EC.eqToPath-pathToEq p
  input-readback1 : EC.eqToPath (EC.pathToEq q) ≡ q
  input-readback1 = EC.eqToPath-pathToEq q
  input-readback2 : EC.eqToPath (EC.pathToEq r) ≡ r
  input-readback2 = EC.eqToPath-pathToEq r
  input-readback3 : EC.eqToPath (EC.pathToEq s) ≡ s
  input-readback3 = EC.eqToPath-pathToEq s
  input-readback4 : EC.eqToPath (EC.pathToEq t) ≡ t
  input-readback4 = EC.eqToPath-pathToEq t

module Loops {ℓA ℓB : Level} (A : Pointed ℓA) (B : Pointed ℓB)
  (e : A ≃∙ Ω B) (u v w y z : typ A) where
  open CubicalInput (fst (fst e) u) (fst (fst e) v) (fst (fst e) w)
    (fst (fst e) y) (fst (fst e) z) public
    using (four-faces-path; five-faces-path; associahedron-path)
