{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridBoxAssembly where

-- A structural finite rectangular decomposition.  Source recursion is
-- on dimension and interval width; no concrete product-grid enumeration
-- or section/cochain implementation is imported.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Order as O
import Cubical.Data.FinData as F
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridOrder using (face-classify)
open import Hopf.Geometry.GridBoxCuts

record CoverData {N n : ℕ} (b l r o : Box N n) : Type₀ where
  field
    leftIn : (p : Cell N n) → Member l p → Member b p
    rightIn : (p : Cell N n) → Member r p → Member b p
    overlapLeft : (p : Cell N n) → Member o p → Member l p
    overlapRight : (p : Cell N n) → Member o p → Member r p
    overlapMember : (p : Cell N n) → Member l p → Member r p → Member o p
    covered : (p : Cell N n) → Member b p → Member l p ⊎ Member r p
open CoverData public

data Assembly {N n : ℕ} (b : Box N n) : Type₀ where
  leaf : (p : Cell N n) → Member b p →
    ((q : Cell N n) → Member b q → (q ≡ p) ⊎ ProperFace q p) → Assembly b
  split : {l r o : Box N n} → CoverData b l r o → Assembly l → Assembly r → Assembly o → Assembly b

-- Changing only the root region by explicit membership maps does not
-- force transports through a recursively indexed assembly value.
rebox : {N n : ℕ} {b c : Box N n} →
  ((p : Cell N n) → Member b p → Member c p) →
  ((p : Cell N n) → Member c p → Member b p) → Assembly b → Assembly c
rebox f g (leaf p here classify) = leaf p (f p here) (λ q m → classify q (g q m))
rebox f g (split d left right seam) = split
  (record
    { leftIn = λ p m → f p (leftIn d p m)
    ; rightIn = λ p m → f p (rightIn d p m)
    ; overlapLeft = overlapLeft d
    ; overlapRight = overlapRight d
    ; overlapMember = overlapMember d
    ; covered = λ p m → covered d p (g p m)
    }) left right seam

record LineLeaf {N : ℕ} (b : Bounds N) : Type₀ where
  field
    top : LineCell N
    here : LineMember b top
    faces : (q : LineCell N) → LineMember b q → LineFace q top
open LineLeaf public

private
  map-bounds-member : {N : ℕ} (b c : Bounds N) →
    F.toℕ (lo b) ≡ F.toℕ (lo c) → F.toℕ (hi b) ≡ F.toℕ (hi c) →
    (p : LineCell N) → LineMember b p → LineMember c p
  map-bounds-member b c e f p m =
    subst (O._≤ lower p) e (fst m) , subst (upper p O.≤_) f (snd m)

  leaf-from-endpoints : {N : ℕ} (b : Bounds N) (p : LineCell N) →
    F.toℕ (lo b) ≡ F.toℕ (lo (line-span p)) →
    F.toℕ (hi b) ≡ F.toℕ (hi (line-span p)) → LineLeaf b
  top (leaf-from-endpoints b p e f) = p
  here (leaf-from-endpoints b p e f) =
    map-bounds-member (line-span p) b (sym e) (sym f) p (line-span-here p)
  faces (leaf-from-endpoints b p e f) q m =
    line-span-face p q (map-bounds-member b (line-span p) e f q m)

zero-width-leaf : {N : ℕ} (b : Bounds N) → F.toℕ (lo b) ≡ F.toℕ (hi b) → LineLeaf b
zero-width-leaf b width = leaf-from-endpoints b (vertex (lo b)) refl (sym width)

one-width-leaf : {N : ℕ} (b : Bounds N) → suc (F.toℕ (lo b)) ≡ F.toℕ (hi b) → LineLeaf b
one-width-leaf {N} b width = leaf-from-endpoints b (edge e)
  (sym (F.weakenRespToℕ e ∙ e-value)) (sym width ∙ cong suc (sym e-value))
  where
  in-range : F.toℕ (lo b) O.< N
  in-range = O.≤-trans (O.≤-reflexive width) (O.pred-≤-pred (F.toℕ<n (hi b)))
  e : F.Fin N
  e = F.fromℕ' N (F.toℕ (lo b)) in-range
  e-value : F.toℕ e ≡ F.toℕ (lo b)
  e-value = F.toFromId' N (F.toℕ (lo b)) in-range

private
  classifier-face : {N n : ℕ} (p : Cell N n) {b : Box N n} →
    ((q : Cell N n) → Member b q → (q ≡ p) ⊎ ProperFace q p) →
    (q : Cell N n) → Member b q → Face q p
  classifier-face p classify q m with classify q m
  ... | inl e = subst (λ t → Face t p) (sym e) (face-refl p)
  ... | inr h = fst h

prefix-cover : {N n : ℕ} (b : Bounds N) {c l r o : Box N n} → CoverData c l r o →
  CoverData (head-box b c) (head-box b l) (head-box b r) (head-box b o)
leftIn (prefix-cover b d) p m F.zero = m F.zero
leftIn (prefix-cover b d) p m (F.suc i) = leftIn d (tail p) (λ j → m (F.suc j)) i
rightIn (prefix-cover b d) p m F.zero = m F.zero
rightIn (prefix-cover b d) p m (F.suc i) = rightIn d (tail p) (λ j → m (F.suc j)) i
overlapLeft (prefix-cover b d) p m F.zero = m F.zero
overlapLeft (prefix-cover b d) p m (F.suc i) = overlapLeft d (tail p) (λ j → m (F.suc j)) i
overlapRight (prefix-cover b d) p m F.zero = m F.zero
overlapRight (prefix-cover b d) p m (F.suc i) = overlapRight d (tail p) (λ j → m (F.suc j)) i
overlapMember (prefix-cover b d) p l r F.zero = l F.zero
overlapMember (prefix-cover b d) p l r (F.suc i) =
  overlapMember d (tail p) (λ j → l (F.suc j)) (λ j → r (F.suc j)) i
covered (prefix-cover b d) p m with covered d (tail p) (λ j → m (F.suc j))
... | inl l = inl λ { F.zero → m F.zero ; (F.suc i) → l i }
... | inr r = inr λ { F.zero → m F.zero ; (F.suc i) → r i }

prefix-assembly : {N n : ℕ} (b : Bounds N) → LineLeaf b →
  (bs : Box N n) → Assembly bs → Assembly (head-box b bs)
prefix-assembly b line bs (leaf p member classify) =
  leaf (top line ∷ p)
    (λ { F.zero → here line ; (F.suc i) → member i })
    (λ q m → face-classify
      (faces line (head q) (m F.zero) , classifier-face p {b = bs} classify (tail q) (λ i → m (F.suc i))))
prefix-assembly b line bs (split {l} {r} {o} d left right seam) = split (prefix-cover b d)
  (prefix-assembly b line l left) (prefix-assembly b line r right) (prefix-assembly b line o seam)

assemble-line-over-tail : {N n : ℕ} (width : ℕ) (b : Bounds N) →
  width + F.toℕ (lo b) ≡ F.toℕ (hi b) →
  (bs : Box N n) → Assembly bs → Assembly (head-box b bs)
assemble-line-over-tail zero b width bs rest = prefix-assembly b (zero-width-leaf b width) bs rest
assemble-line-over-tail (suc zero) b width bs rest = prefix-assembly b (one-width-leaf b width) bs rest
assemble-line-over-tail {N} (suc (suc w)) b width bs rest = split cut
  (assemble-line-over-tail (suc w) C.left (sym mid-value) bs rest)
  (prefix-assembly C.right (one-width-leaf C.right (cong suc mid-value ∙ width)) bs rest)
  (prefix-assembly C.seam (zero-width-leaf C.seam refl) bs rest)
  where
  mid-natural : ℕ
  mid-natural = suc w + F.toℕ (lo b)
  mid≤hi-natural : mid-natural O.≤ F.toℕ (hi b)
  mid≤hi-natural = subst (mid-natural O.≤_) width O.≤-sucℕ
  mid-in-range : mid-natural O.< suc N
  mid-in-range = O.≤<-trans mid≤hi-natural (F.toℕ<n (hi b))
  mid : F.Fin (suc N)
  mid = F.fromℕ' (suc N) mid-natural mid-in-range
  mid-value : F.toℕ mid ≡ mid-natural
  mid-value = F.toFromId' (suc N) mid-natural mid-in-range
  lo≤mid : F.toℕ (lo b) O.≤ F.toℕ mid
  lo≤mid = subst (F.toℕ (lo b) O.≤_) (sym mid-value) O.≤SumRight
  mid≤hi : F.toℕ mid O.≤ F.toℕ (hi b)
  mid≤hi = subst (O._≤ F.toℕ (hi b)) (sym mid-value) mid≤hi-natural
  module C = Cut b mid lo≤mid mid≤hi
  module D = C.Over bs
  cut : CoverData D.whole-box D.left-box D.right-box D.overlap-box
  cut = record
    { leftIn = D.left-in
    ; rightIn = D.right-in
    ; overlapLeft = D.overlap-left
    ; overlapRight = D.overlap-right
    ; overlapMember = D.overlap-member
    ; covered = D.covered
    }

-- Clients need the established finite assembly as proof input, not a
-- normalized enumeration of a concrete Cartesian grid.  This ordinary
-- checked opacity boundary keeps that expansion out of downstream
-- conversion; the leaf/cut functions above remain explicit.
abstract
  assemble : {N : ℕ} (n : ℕ) (b : Box N n) → Assembly b
  assemble zero b = leaf [] (λ ()) (λ { [] m → inl refl })
  assemble (suc n) b = rebox
    (λ p m → λ { F.zero → m F.zero ; (F.suc i) → m (F.suc i) })
    (λ p m → λ { F.zero → m F.zero ; (F.suc i) → m (F.suc i) })
    (assemble-line-over-tail (fst (ordered (b F.zero))) (b F.zero) (snd (ordered (b F.zero)))
      (λ i → b (F.suc i)) (assemble n (λ i → b (F.suc i))))
