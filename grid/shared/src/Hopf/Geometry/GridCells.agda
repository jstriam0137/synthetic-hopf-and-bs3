{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridCells where

-- Finite bounded cubical cells, without enumerating the product grid.
-- Incidence lives in ordinary hProps.  Its proof objects are not erased
-- by a strict conversion principle.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; sucn≠n)
open import Cubical.Data.Nat.Order
  using (_≤_; _<_; isProp≤; ≤-refl; zero-≤; ≤-trans; ≤-reflexive;
    ≤-sucℕ; ≤-+-≤; <-trans; ≤Dec; <Dec)
import Cubical.Data.FinData as F
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎; discrete⊎)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; Dec×; Discrete→isSet)
open import Cubical.Data.Vec.Base public using (Vec; []; _∷_; head; tail)
import Cubical.Data.Vec.Properties as VecProperties

-- N edges and N+1 vertices.  N is the mesh parameter, not a product
-- cardinality that the checker would need to normalize.
LineCell : ℕ → Type₀
LineCell N = F.Fin (suc N) ⊎ F.Fin N

pattern vertex i = inl i
pattern edge i = inr i

line-discrete : (N : ℕ) → Discrete (LineCell N)
line-discrete N = discrete⊎ F.discreteFin F.discreteFin

line-set : (N : ℕ) → isSet (LineCell N)
line-set N = Discrete→isSet (line-discrete N)

lower upper : {N : ℕ} → LineCell N → ℕ
lower (vertex i) = F.toℕ i
lower (edge i) = F.toℕ i
upper (vertex i) = F.toℕ i
upper (edge i) = suc (F.toℕ i)

LineFace : {N : ℕ} → LineCell N → LineCell N → Type₀
LineFace (vertex i) (vertex j) = i ≡ j
LineFace (vertex i) (edge j) = (i ≡ F.weakenFin j) ⊎ (i ≡ F.suc j)
LineFace (edge i) (vertex j) = ⊥
LineFace (edge i) (edge j) = i ≡ j

private
  sum-dec : {A B : Type₀} → Dec A → Dec B → Dec (A ⊎ B)
  sum-dec (yes a) _ = yes (inl a)
  sum-dec (no na) (yes b) = yes (inr b)
  sum-dec (no na) (no nb) = no λ { (inl a) → na a ; (inr b) → nb b }

  distinct-endpoints : {N : ℕ} (i : F.Fin N) →
    F.weakenFin i ≡ F.suc i → ⊥
  distinct-endpoints i p =
    sucn≠n (sym (sym (F.weakenRespToℕ i) ∙ cong F.toℕ p))

line-face-prop : {N : ℕ} (p q : LineCell N) → isProp (LineFace p q)
line-face-prop (vertex i) (vertex j) = F.isSetFin i j
line-face-prop (vertex i) (edge j) = isProp⊎
  (F.isSetFin i (F.weakenFin j)) (F.isSetFin i (F.suc j))
  (λ p q → distinct-endpoints j (sym p ∙ q))
line-face-prop (edge i) (vertex j) = isProp⊥
line-face-prop (edge i) (edge j) = F.isSetFin i j

line-face-dec : {N : ℕ} (p q : LineCell N) → Dec (LineFace p q)
line-face-dec (vertex i) (vertex j) = F.discreteFin i j
line-face-dec (vertex i) (edge j) =
  sum-dec (F.discreteFin i (F.weakenFin j)) (F.discreteFin i (F.suc j))
line-face-dec (edge i) (vertex j) = no (λ ())
line-face-dec (edge i) (edge j) = F.discreteFin i j

line-face-refl : {N : ℕ} (p : LineCell N) → LineFace p p
line-face-refl (vertex i) = refl
line-face-refl (edge i) = refl

line-face-trans : {N : ℕ} {p q r : LineCell N} →
  LineFace p q → LineFace q r → LineFace p r
line-face-trans {p = vertex i} {q = vertex j} {r} p q =
  subst (λ k → LineFace (vertex k) r) (sym p) q
line-face-trans {p = vertex i} {q = edge j} {r = vertex k} p ()
line-face-trans {p = vertex i} {q = edge j} {r = edge k} p q =
  subst (λ k → LineFace (vertex i) (edge k)) q p
line-face-trans {p = edge i} {q = vertex j} ()
line-face-trans {p = edge i} {q = edge j} {r = vertex k} p ()
line-face-trans {p = edge i} {q = edge j} {r = edge k} p q = p ∙ q

line-rank : {N : ℕ} → LineCell N → ℕ
line-rank (vertex _) = 0
line-rank (edge _) = 1

line-rank-monotone : {N : ℕ} {p q : LineCell N} →
  LineFace p q → line-rank p ≤ line-rank q
line-rank-monotone {p = vertex i} {q = vertex j} h = ≤-refl
line-rank-monotone {p = vertex i} {q = edge j} h = zero-≤
line-rank-monotone {p = edge i} {q = vertex j} ()
line-rank-monotone {p = edge i} {q = edge j} h = ≤-refl

line-rank-bound : {N : ℕ} (p : LineCell N) → line-rank p ≤ 1
line-rank-bound (vertex _) = zero-≤
line-rank-bound (edge _) = ≤-refl

line-face-bounds : {N : ℕ} {p q : LineCell N} →
  LineFace p q → (lower q ≤ lower p) × (upper p ≤ upper q)
line-face-bounds {p = vertex i} {q = vertex j} h =
  ≤-reflexive (sym (cong F.toℕ h)) , ≤-reflexive (cong F.toℕ h)
line-face-bounds {p = vertex i} {q = edge j} (inl h) =
  ≤-reflexive (sym e) , ≤-trans (≤-reflexive e) ≤-sucℕ
  where e = cong F.toℕ h ∙ F.weakenRespToℕ j
line-face-bounds {p = vertex i} {q = edge j} (inr h) =
  ≤-trans ≤-sucℕ (≤-reflexive (sym e)) , ≤-reflexive e
  where e = cong F.toℕ h
line-face-bounds {p = edge i} {q = vertex j} ()
line-face-bounds {p = edge i} {q = edge j} h =
  ≤-reflexive (sym (cong F.toℕ h)) , ≤-reflexive (cong (λ k → suc (F.toℕ k)) h)

Cell : ℕ → ℕ → Type₀
Cell N n = Vec (LineCell N) n

cell-set : (N n : ℕ) → isSet (Cell N n)
cell-set N n = VecProperties.VecPath.isOfHLevelVec 0 n (line-set N)

Face : {N n : ℕ} → Cell N n → Cell N n → Type₀
Face {n = zero} p q = Unit
Face {n = suc n} p q = LineFace (head p) (head q) × Face (tail p) (tail q)

face-prop : {N n : ℕ} (p q : Cell N n) → isProp (Face p q)
face-prop {n = zero} p q = isPropUnit
face-prop {n = suc n} p q =
  isProp× (line-face-prop (head p) (head q)) (face-prop (tail p) (tail q))

face-dec : {N n : ℕ} (p q : Cell N n) → Dec (Face p q)
face-dec {n = zero} p q = yes tt
face-dec {n = suc n} p q =
  Dec× (line-face-dec (head p) (head q)) (face-dec (tail p) (tail q))

face-refl : {N n : ℕ} (p : Cell N n) → Face p p
face-refl {n = zero} p = tt
face-refl {n = suc n} p = line-face-refl (head p) , face-refl (tail p)

face-trans : {N n : ℕ} {p q r : Cell N n} → Face p q → Face q r → Face p r
face-trans {n = zero} h k = tt
face-trans {n = suc n} h k =
  line-face-trans (fst h) (fst k) , face-trans (snd h) (snd k)

rank : {N n : ℕ} → Cell N n → ℕ
rank {n = zero} p = 0
rank {n = suc n} p = line-rank (head p) + rank (tail p)

rank-monotone : {N n : ℕ} {p q : Cell N n} → Face p q → rank p ≤ rank q
rank-monotone {n = zero} h = ≤-refl
rank-monotone {n = suc n} h = ≤-+-≤ (line-rank-monotone (fst h)) (rank-monotone (snd h))

rank-bound : {N n : ℕ} (p : Cell N n) → rank p ≤ n
rank-bound {n = zero} p = ≤-refl
rank-bound {n = suc n} p = ≤-+-≤ (line-rank-bound (head p)) (rank-bound (tail p))

ProperFace : {N n : ℕ} → Cell N n → Cell N n → Type₀
ProperFace p q = Face p q × (rank p < rank q)

proper-prop : {N n : ℕ} (p q : Cell N n) → isProp (ProperFace p q)
proper-prop p q = isProp× (face-prop p q) isProp≤

proper-dec : {N n : ℕ} (p q : Cell N n) → Dec (ProperFace p q)
proper-dec p q = Dec× (face-dec p q) (<Dec (rank p) (rank q))

proper-trans : {N n : ℕ} {p q r : Cell N n} →
  ProperFace p q → ProperFace q r → ProperFace p r
proper-trans h k = face-trans (fst h) (fst k) , <-trans (snd h) (snd k)

coordinate : {N n : ℕ} → Cell N n → F.Fin n → LineCell N
coordinate {n = zero} p ()
coordinate {n = suc n} p F.zero = head p
coordinate {n = suc n} p (F.suc i) = coordinate (tail p) i

face-coordinate : {N n : ℕ} {p q : Cell N n} →
  Face p q → (i : F.Fin n) → LineFace (coordinate p i) (coordinate q i)
face-coordinate {n = zero} h ()
face-coordinate {n = suc n} h F.zero = fst h
face-coordinate {n = suc n} h (F.suc i) = face-coordinate (snd h) i

line-vertex : {N : ℕ} → LineCell N → Bool → F.Fin (suc N)
line-vertex (vertex i) b = i
line-vertex (edge i) false = F.weakenFin i
line-vertex (edge i) true = F.suc i

line-choice-lift : {N : ℕ} {p q : LineCell N} → LineFace p q → Bool → Bool
line-choice-lift {p = vertex i} {q = vertex j} h b = b
line-choice-lift {p = vertex i} {q = edge j} (inl h) b = false
line-choice-lift {p = vertex i} {q = edge j} (inr h) b = true
line-choice-lift {p = edge i} {q = vertex j} ()
line-choice-lift {p = edge i} {q = edge j} h b = b

line-vertex-lift : {N : ℕ} {p q : LineCell N} (h : LineFace p q) (b : Bool) →
  line-vertex p b ≡ line-vertex q (line-choice-lift h b)
line-vertex-lift {p = vertex i} {q = vertex j} h b = h
line-vertex-lift {p = vertex i} {q = edge j} (inl h) b = h
line-vertex-lift {p = vertex i} {q = edge j} (inr h) b = h
line-vertex-lift {p = edge i} {q = vertex j} ()
line-vertex-lift {p = edge i} {q = edge j} h b = cong (λ k → line-vertex (edge k) b) h

VertexChoice : ℕ → Type₀
VertexChoice n = F.Fin n → Bool

vertex-vector : {N n : ℕ} → Cell N n → VertexChoice n → F.Fin n → F.Fin (suc N)
vertex-vector p b i = line-vertex (coordinate p i) (b i)

choice-lift : {N n : ℕ} {p q : Cell N n} → Face p q → VertexChoice n → VertexChoice n
choice-lift h b i = line-choice-lift (face-coordinate h i) (b i)

vertex-lift : {N n : ℕ} {p q : Cell N n} (h : Face p q) (b : VertexChoice n) →
  vertex-vector p b ≡ vertex-vector q (choice-lift h b)
vertex-lift h b = funExt λ i → line-vertex-lift (face-coordinate h i) (b i)
