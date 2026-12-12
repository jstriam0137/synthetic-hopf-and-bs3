{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridBoxCuts where

-- Concrete principal boxes and rectangular cuts.  Cover and overlap maps
-- are ordinary proof functions, suitable for the section assembly API.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Nat.Order as O
import Cubical.Data.FinData as F
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridOrder using (face-classify)

line-span : {N : ℕ} → LineCell N → Bounds N
line-span (vertex i) = point-bounds i
line-span (edge i) = bounds (F.weakenFin i) (F.suc i)
  (subst (O._≤ suc (F.toℕ i)) (sym (F.weakenRespToℕ i)) O.≤-sucℕ)

line-span-here : {N : ℕ} (p : LineCell N) → LineMember (line-span p) p
line-span-here (vertex i) = O.≤-refl , O.≤-refl
line-span-here (edge i) = O.≤-reflexive (F.weakenRespToℕ i) , O.≤-refl

line-face-in-span : {N : ℕ} (p q : LineCell N) → LineFace q p → LineMember (line-span p) q
line-face-in-span p q h = line-member-down (line-span p) h (line-span-here p)

line-span-face : {N : ℕ} (p q : LineCell N) → LineMember (line-span p) q → LineFace q p
line-span-face (vertex i) q m =
  subst (λ t → LineFace t (vertex i)) (sym (point-member-is-vertex i q m)) (line-face-refl (vertex i))
line-span-face (edge i) (vertex j) m with O.≤-split
  (subst (O._≤ F.toℕ j) (F.weakenRespToℕ i) (fst m))
... | inl h = inr (F.inj-toℕ (O.≤-antisym (snd m) h))
... | inr e = inl (F.inj-toℕ (sym e ∙ sym (F.weakenRespToℕ i)))
line-span-face (edge i) (edge j) m = F.inj-toℕ
  (O.≤-antisym (O.pred-≤-pred (snd m))
    (subst (O._≤ F.toℕ j) (F.weakenRespToℕ i) (fst m)))

cell-span : {N n : ℕ} → Cell N n → Box N n
cell-span p i = line-span (coordinate p i)

private
  face-from-coordinates : {N n : ℕ} (p q : Cell N n) →
    ((i : F.Fin n) → LineFace (coordinate p i) (coordinate q i)) → Face p q
  face-from-coordinates {n = zero} p q h = tt
  face-from-coordinates {n = suc n} p q h =
    h F.zero , face-from-coordinates (tail p) (tail q) (λ i → h (F.suc i))

face-in-span : {N n : ℕ} (p q : Cell N n) → Face q p → Member (cell-span p) q
face-in-span p q h i = line-face-in-span (coordinate p i) (coordinate q i) (face-coordinate h i)

span-face : {N n : ℕ} (p q : Cell N n) → Member (cell-span p) q → Face q p
span-face p q m = face-from-coordinates q p λ i → line-span-face (coordinate p i) (coordinate q i) (m i)

span-here : {N n : ℕ} (p : Cell N n) → Member (cell-span p) p
span-here p = face-in-span p p (face-refl p)

span-classify : {N n : ℕ} (p q : Cell N n) →
  Member (cell-span p) q → (q ≡ p) ⊎ ProperFace q p
span-classify p q m = face-classify (span-face p q m)

head-box : {N n : ℕ} → Bounds N → Box N n → Box N (suc n)
head-box b bs F.zero = b
head-box b bs (F.suc i) = bs i

-- No unit cell can cross an integral cut strictly on both sides.
line-cut-cover : {N : ℕ} (k : ℕ) (p : LineCell N) →
  (upper p O.≤ k) ⊎ (k O.≤ lower p)
line-cut-cover k (vertex i) with O.splitℕ-≤ (F.toℕ i) k
... | inl h = inl h
... | inr h = inr (O.<-weaken h)
line-cut-cover k (edge i) with O.splitℕ-≤ (suc (F.toℕ i)) k
... | inl h = inl h
... | inr h = inr (O.pred-≤-pred h)

module Cut {N : ℕ} (b : Bounds N) (k : F.Fin (suc N))
  (lo≤cut : F.toℕ (lo b) O.≤ F.toℕ k)
  (cut≤hi : F.toℕ k O.≤ F.toℕ (hi b)) where

  left right seam : Bounds N
  left = bounds (lo b) k lo≤cut
  right = bounds k (hi b) cut≤hi
  seam = point-bounds k

  line-left-in : (p : LineCell N) → LineMember left p → LineMember b p
  line-left-in p m = fst m , O.≤-trans (snd m) cut≤hi

  line-right-in : (p : LineCell N) → LineMember right p → LineMember b p
  line-right-in p m = O.≤-trans lo≤cut (fst m) , snd m

  line-overlap-left : (p : LineCell N) → LineMember seam p → LineMember left p
  line-overlap-left p m = O.≤-trans lo≤cut (fst m) , snd m

  line-overlap-right : (p : LineCell N) → LineMember seam p → LineMember right p
  line-overlap-right p m = fst m , O.≤-trans (snd m) cut≤hi

  line-overlap-member : (p : LineCell N) → LineMember left p → LineMember right p → LineMember seam p
  line-overlap-member p l r = fst r , snd l

  line-covered : (p : LineCell N) → LineMember b p → LineMember left p ⊎ LineMember right p
  line-covered p m with line-cut-cover (F.toℕ k) p
  ... | inl h = inl (fst m , h)
  ... | inr h = inr (h , snd m)

  module Over {n : ℕ} (bs : Box N n) where
    whole-box left-box right-box overlap-box : Box N (suc n)
    whole-box = head-box b bs
    left-box = head-box left bs
    right-box = head-box right bs
    overlap-box = head-box seam bs

    left-in : (p : Cell N (suc n)) → Member left-box p → Member whole-box p
    left-in p m F.zero = line-left-in (head p) (m F.zero)
    left-in p m (F.suc i) = m (F.suc i)

    right-in : (p : Cell N (suc n)) → Member right-box p → Member whole-box p
    right-in p m F.zero = line-right-in (head p) (m F.zero)
    right-in p m (F.suc i) = m (F.suc i)

    overlap-left : (p : Cell N (suc n)) → Member overlap-box p → Member left-box p
    overlap-left p m F.zero = line-overlap-left (head p) (m F.zero)
    overlap-left p m (F.suc i) = m (F.suc i)

    overlap-right : (p : Cell N (suc n)) → Member overlap-box p → Member right-box p
    overlap-right p m F.zero = line-overlap-right (head p) (m F.zero)
    overlap-right p m (F.suc i) = m (F.suc i)

    overlap-member : (p : Cell N (suc n)) → Member left-box p → Member right-box p → Member overlap-box p
    overlap-member p l r F.zero = line-overlap-member (head p) (l F.zero) (r F.zero)
    overlap-member p l r (F.suc i) = l (F.suc i)

    covered : (p : Cell N (suc n)) → Member whole-box p → Member left-box p ⊎ Member right-box p
    covered p m with line-covered (head p) (m F.zero)
    ... | inl l = inl λ { F.zero → l ; (F.suc i) → m (F.suc i) }
    ... | inr r = inr λ { F.zero → r ; (F.suc i) → m (F.suc i) }
