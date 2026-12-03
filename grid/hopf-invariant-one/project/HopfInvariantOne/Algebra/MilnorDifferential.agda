{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorDifferential where

-- The full countable Milnor polynomial differentials C³→C⁴→C⁵
-- compose to zero. Ordered trees describe generator images; convolution
-- associativity makes their value depend only on the ordered leaf list.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Tactics.CommRingSolver
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorConvolution as CV
import HopfInvariantOne.Algebra.MilnorCoassociativity as CA

data Tree (S : Type₀) : Type₀ where
  leaf : S → Tree S
  branch : Tree S → Tree S → Tree S

data Word (S : Type₀) : Type₀ where
  last : S → Word S
  cons : S → Word S → Word S

append : {S : Type₀} → Word S → Word S → Word S
append (last s) w = cons s w
append (cons s v) w = cons s (append v w)

flatten : {S : Type₀} → Tree S → Word S
flatten (leaf s) = last s
flatten (branch t u) = append (flatten t) (flatten u)

substituteTree : {S T : Type₀} → (S → Tree T) → Tree S → Tree T
substituteTree f (leaf s) = f s
substituteTree f (branch t u) = branch (substituteTree f t) (substituteTree f u)

imageTree : {S : Type₀} → MC.SlotImage S → Tree S
imageTree (MC.singleSlot s) = leaf s
imageTree (MC.splitSlot l r) = branch (leaf l) (leaf r)

module TreeEvaluation {S : Type₀} (R : CommRing ℓ-zero)
  (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (values : S → ℕ → R .fst) where
  module C = CV.Construction R two-zero
  module G = CA.ConvolutionCongruence R two-zero

  treeValue : Tree S → ℕ → R .fst
  treeValue (leaf s) = values s
  treeValue (branch t u) = C.convolution (treeValue t) (treeValue u)

  wordValue : Word S → ℕ → R .fst
  wordValue (last s) = values s
  wordValue (cons s w) = C.convolution (values s) (wordValue w)

  append-value : (v w : Word S) (n : ℕ)
    → wordValue (append v w) n ≡ C.convolution (wordValue v) (wordValue w) n
  append-value (last s) w n = refl
  append-value (cons s v) w n = G.convolution-cong
    (values s) (wordValue (append v w)) (values s)
    (C.convolution (wordValue v) (wordValue w))
    (λ _ → refl) (append-value v w) n
    ∙ sym (C.convolution-associative (values s) (wordValue v) (wordValue w) n)

  flatten-value : (t : Tree S) (n : ℕ) → treeValue t n ≡ wordValue (flatten t) n
  flatten-value (leaf s) n = refl
  flatten-value (branch t u) n = G.convolution-cong
    (treeValue t) (treeValue u) (wordValue (flatten t)) (wordValue (flatten u))
    (flatten-value t) (flatten-value u) n
    ∙ sym (append-value (flatten t) (flatten u) n)

  same-leaves : (t u : Tree S) → flatten t ≡ flatten u
    → (n : ℕ) → treeValue t n ≡ treeValue u n
  same-leaves t u p n = flatten-value t n
    ∙ cong (λ w → wordValue w n) p ∙ sym (flatten-value u n)

module SlotTrees (S : Type₀) where
  module T = M.Slots S
  module I = MC.SlotInterpretation S
  module E = TreeEvaluation (M.TensorRing S) (CP.two-zero (S × ℕ)) T.ξ

  image-value : (i : MC.SlotImage S) (n : ℕ)
    → I.interpretImage i n ≡ E.treeValue (imageTree i) n
  image-value (MC.singleSlot s) n = refl
  image-value (MC.splitSlot l r) n = CA.InSlots.delta-convolution S l r n

private
  two-zero₄ = CP.two-zero (F.Fin 4 × ℕ)
  two-zero₅ = CP.two-zero (F.Fin 5 × ℕ)

module T₄ = SlotTrees (F.Fin 4)
module T₅ = SlotTrees (F.Fin 5)
module R⁴ = CommRingStr (M.C⁴ .snd)
module R⁵ = CommRingStr (MC.C⁵ .snd)

face₃ : F.Fin 5 → CommRingHom M.C³ M.C⁴
face₃ F.zero = M.outerLeft
face₃ F.one = MC.coface F.zero
face₃ F.two = MC.coface F.one
face₃ F.three = MC.coface F.two
face₃ F.four = M.outerRight

face₄ : F.Fin 6 → CommRingHom M.C⁴ MC.C⁵
face₄ F.zero = MC.outerLeft₄
face₄ F.one = MC.coface F.zero
face₄ F.two = MC.coface F.one
face₄ F.three = MC.coface F.two
face₄ F.four = MC.coface F.three
face₄ F.five = MC.outerRight₄

placement₃ : F.Fin 5 → F.Fin 3 → MC.SlotImage (F.Fin 4)
placement₃ F.zero s = MC.singleSlot (F.suc s)
placement₃ F.one s = MC.placement F.zero s
placement₃ F.two s = MC.placement F.one s
placement₃ F.three s = MC.placement F.two s
placement₃ F.four s = MC.singleSlot (F.weakenFin s)

placement₄ : F.Fin 6 → F.Fin 4 → MC.SlotImage (F.Fin 5)
placement₄ F.zero s = MC.singleSlot (F.suc s)
placement₄ F.one s = MC.placement F.zero s
placement₄ F.two s = MC.placement F.one s
placement₄ F.three s = MC.placement F.two s
placement₄ F.four s = MC.placement F.three s
placement₄ F.five s = MC.singleSlot (F.weakenFin s)

face₃-generator : (p : F.Fin 5) (s : F.Fin 3) (n : ℕ)
  → face₃ p .fst (M.Three.ξ s n) ≡ T₄.I.interpretImage (placement₃ p s) n
face₃-generator F.zero s zero = refl
face₃-generator F.zero s (suc n) = refl
face₃-generator F.one = MC.Coface.ξ-image F.zero
face₃-generator F.two = MC.Coface.ξ-image F.one
face₃-generator F.three = MC.Coface.ξ-image F.two
face₃-generator F.four s zero = refl
face₃-generator F.four s (suc n) = refl

face₄-generator : (p : F.Fin 6) (s : F.Fin 4) (n : ℕ)
  → face₄ p .fst (M.Four.ξ s n) ≡ T₅.I.interpretImage (placement₄ p s) n
face₄-generator F.zero s zero = refl
face₄-generator F.zero s (suc n) = refl
face₄-generator F.one = MC.Coface.ξ-image F.zero
face₄-generator F.two = MC.Coface.ξ-image F.one
face₄-generator F.three = MC.Coface.ξ-image F.two
face₄-generator F.four = MC.Coface.ξ-image F.three
face₄-generator F.five s zero = refl
face₄-generator F.five s (suc n) = refl

face₃-tree : (p : F.Fin 5) (s : F.Fin 3) (n : ℕ)
  → face₃ p .fst (M.Three.ξ s n) ≡ T₄.E.treeValue (imageTree (placement₃ p s)) n
face₃-tree p s n = face₃-generator p s n ∙ T₄.image-value (placement₃ p s) n

face₄-tree : (p : F.Fin 6) (s : F.Fin 4) (n : ℕ)
  → face₄ p .fst (M.Four.ξ s n) ≡ T₅.E.treeValue (imageTree (placement₄ p s)) n
face₄-tree p s n = face₄-generator p s n ∙ T₅.image-value (placement₄ p s) n

module FaceNaturality (p : F.Fin 6) = CV.Morphism M.C⁴ MC.C⁵ two-zero₄ two-zero₅ (face₄ p)

tree-map : (p : F.Fin 6) (t : Tree (F.Fin 4)) (n : ℕ)
  → face₄ p .fst (T₄.E.treeValue t n)
    ≡ T₅.E.treeValue (substituteTree (λ s → imageTree (placement₄ p s)) t) n
tree-map p (leaf s) n = face₄-tree p s n
tree-map p (branch t u) n = FaceNaturality.convolution-image p
  (T₄.E.treeValue t) (T₄.E.treeValue u) n
  ∙ T₅.E.G.convolution-cong
    (λ i → face₄ p .fst (T₄.E.treeValue t i))
    (λ i → face₄ p .fst (T₄.E.treeValue u i))
    (T₅.E.treeValue (substituteTree (λ s → imageTree (placement₄ p s)) t))
    (T₅.E.treeValue (substituteTree (λ s → imageTree (placement₄ p s)) u))
    (tree-map p t) (tree-map p u) n

compositeTree : F.Fin 5 → F.Fin 6 → F.Fin 3 → Tree (F.Fin 5)
compositeTree p q s = substituteTree (λ t → imageTree (placement₄ q t))
  (imageTree (placement₃ p s))

composite-image : (p : F.Fin 5) (q : F.Fin 6) (s : F.Fin 3) (n : ℕ)
  → face₄ q .fst (face₃ p .fst (M.Three.ξ s n)) ≡ T₅.E.treeValue (compositeTree p q s) n
composite-image p q s n = cong (face₄ q .fst) (face₃-tree p s n)
  ∙ tree-map q (imageTree (placement₃ p s)) n

data CofacePair : Type₀ where
  p01 p02 p03 p04 p05 p12 p13 p14 p15 p23 p24 p25 p34 p35 p45 : CofacePair

inner nextInner : CofacePair → F.Fin 5
inner p01 = F.zero
inner p02 = F.zero
inner p03 = F.zero
inner p04 = F.zero
inner p05 = F.zero
inner p12 = F.one
inner p13 = F.one
inner p14 = F.one
inner p15 = F.one
inner p23 = F.two
inner p24 = F.two
inner p25 = F.two
inner p34 = F.three
inner p35 = F.three
inner p45 = F.four
nextInner p01 = F.zero
nextInner p02 = F.one
nextInner p03 = F.two
nextInner p04 = F.three
nextInner p05 = F.four
nextInner p12 = F.one
nextInner p13 = F.two
nextInner p14 = F.three
nextInner p15 = F.four
nextInner p23 = F.two
nextInner p24 = F.three
nextInner p25 = F.four
nextInner p34 = F.three
nextInner p35 = F.four
nextInner p45 = F.four

outer nextOuter : CofacePair → F.Fin 6
outer p = F.suc (nextInner p)
nextOuter p = F.weakenFin (inner p)

private
  three-cases : {P : F.Fin 3 → Type₀} → P F.zero → P F.one → P F.two → (s : F.Fin 3) → P s
  three-cases p q r F.zero = p
  three-cases p q r F.one = q
  three-cases p q r F.two = r

-- These finite constructor checks compare ordered output-slot lists,
-- not polynomial expressions or assumed coface axioms.
same-output-slots : (p : CofacePair) (s : F.Fin 3)
  → flatten (compositeTree (inner p) (outer p) s)
    ≡ flatten (compositeTree (nextInner p) (nextOuter p) s)
same-output-slots p01 = three-cases refl refl refl
same-output-slots p02 = three-cases refl refl refl
same-output-slots p03 = three-cases refl refl refl
same-output-slots p04 = three-cases refl refl refl
same-output-slots p05 = three-cases refl refl refl
same-output-slots p12 = three-cases refl refl refl
same-output-slots p13 = three-cases refl refl refl
same-output-slots p14 = three-cases refl refl refl
same-output-slots p15 = three-cases refl refl refl
same-output-slots p23 = three-cases refl refl refl
same-output-slots p24 = three-cases refl refl refl
same-output-slots p25 = three-cases refl refl refl
same-output-slots p34 = three-cases refl refl refl
same-output-slots p35 = three-cases refl refl refl
same-output-slots p45 = three-cases refl refl refl

generator-pair : (p : CofacePair) (s : F.Fin 3) (n : ℕ)
  → face₄ (outer p) .fst (face₃ (inner p) .fst (M.Three.ξ s n))
    ≡ face₄ (nextOuter p) .fst (face₃ (nextInner p) .fst (M.Three.ξ s n))
generator-pair p s n = composite-image (inner p) (outer p) s n
  ∙ T₅.E.same-leaves (compositeTree (inner p) (outer p) s)
      (compositeTree (nextInner p) (nextOuter p) s) (same-output-slots p s) n
  ∙ sym (composite-image (nextInner p) (nextOuter p) s n)

coface-pair : (p : CofacePair) (x : M.C³ .fst)
  → face₄ (outer p) .fst (face₃ (inner p) .fst x)
    ≡ face₄ (nextOuter p) .fst (face₃ (nextInner p) .fst x)
coface-pair p = CP.hom-agreement f g
  (λ b → coefficient-image f b ∙ sym (coefficient-image g b))
  (λ { (s , n) → generator-pair p s (suc n) })
  where
  f = face₄ (outer p) ∘cr face₃ (inner p)
  g = face₄ (nextOuter p) ∘cr face₃ (nextInner p)
  coefficient-image : (h : CommRingHom M.C³ MC.C⁵) (b : Bool)
    → h .fst (CP.Polynomial.const b) ≡ CP.Polynomial.const b
  coefficient-image h false = IsCommRingHom.pres0 (h .snd)
  coefficient-image h true = IsCommRingHom.pres1 (h .snd)

module Sums {ℓ} (R : CommRing ℓ) where
  open CommRingStr (R .snd)

  five : R .fst → R .fst → R .fst → R .fst → R .fst → R .fst
  five a b c d e = a + b + c + d + e

  six : R .fst → R .fst → R .fst → R .fst → R .fst → R .fst → R .fst
  six a b c d e f = a + b + c + d + e + f

  regroup-five : (a b c d e : R .fst) → (a + ((b + c) + d)) + e ≡ five a b c d e
  regroup-five a b c d e = solve! R

module SumHom {ℓ ℓ'} {R : CommRing ℓ} {S : CommRing ℓ'} (h : CommRingHom R S) where
  module A = CommRingStr (R .snd)
  module B = CommRingStr (S .snd)
  module AS = Sums R
  module BS = Sums S
  module H = IsCommRingHom (h .snd)

  five-image : (a b c d e : R .fst)
    → h .fst (AS.five a b c d e) ≡ BS.five (h .fst a) (h .fst b) (h .fst c) (h .fst d) (h .fst e)
  five-image a b c d e = H.pres+ (((a A.+ b) A.+ c) A.+ d) e
    ∙ cong (B._+ (h .fst e))
      (H.pres+ ((a A.+ b) A.+ c) d
       ∙ cong (B._+ (h .fst d))
         (H.pres+ (a A.+ b) c ∙ cong (B._+ (h .fst c)) (H.pres+ a b)))

module PairedCancellation {ℓ} (R : CommRing ℓ)
  (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r) where
  open CommRingStr (R .snd)
  open Sums R
  module C = CF.CharacteristicTwo R two-zero

  fifteen-pairs-zero : (a b c d e f g h i j k l m n o : R .fst)
    → six (five a b c d e) (five a f g h i) (five b f j k l)
        (five c g j m n) (five d h k m o) (five e i l n o) ≡ 0r
  fifteen-pairs-zero a b c d e f g h i j k l m n o = rearrange ∙ C.double-zero total
    where
    total = five a b c d e + five f g h i j + five k l m n o
    rearrange : six (five a b c d e) (five a f g h i) (five b f j k l)
        (five c g j m n) (five d h k m o) (five e i l n o) ≡ total + total
    rearrange = solve! R

module S₄ = Sums M.C⁴
module S₅ = Sums MC.C⁵

sum-faces₃ : M.C³ .fst → M.C⁴ .fst
sum-faces₃ x = S₄.five (face₃ F.zero .fst x) (face₃ F.one .fst x)
  (face₃ F.two .fst x) (face₃ F.three .fst x) (face₃ F.four .fst x)

boundary₃-as-sum : (x : M.C³ .fst) → M.boundary₃ x ≡ sum-faces₃ x
boundary₃-as-sum x =
  (λ i → (M.outerLeft .fst x R⁴.+
    ((sym (MC.coface₃₁ x) i R⁴.+ sym (MC.coface₃₂ x) i)
      R⁴.+ sym (MC.coface₃₃ x) i)) R⁴.+ M.outerRight .fst x)
  ∙ S₄.regroup-five (face₃ F.zero .fst x) (face₃ F.one .fst x)
      (face₃ F.two .fst x) (face₃ F.three .fst x) (face₃ F.four .fst x)

row : F.Fin 6 → M.C³ .fst → MC.C⁵ .fst
row q x = S₅.five
  (face₄ q .fst (face₃ F.zero .fst x)) (face₄ q .fst (face₃ F.one .fst x))
  (face₄ q .fst (face₃ F.two .fst x)) (face₄ q .fst (face₃ F.three .fst x))
  (face₄ q .fst (face₃ F.four .fst x))

matrix : M.C³ .fst → MC.C⁵ .fst
matrix x = S₅.six (row F.zero x) (row F.one x) (row F.two x)
  (row F.three x) (row F.four x) (row F.five x)

row-image : (q : F.Fin 6) (x : M.C³ .fst) → face₄ q .fst (sum-faces₃ x) ≡ row q x
row-image q x = SumHom.five-image (face₄ q)
  (face₃ F.zero .fst x) (face₃ F.one .fst x) (face₃ F.two .fst x)
  (face₃ F.three .fst x) (face₃ F.four .fst x)

expanded-differential : (x : M.C³ .fst) → MC.boundary₄ (M.boundary₃ x) ≡ matrix x
expanded-differential x = cong MC.boundary₄ (boundary₃-as-sum x)
  ∙ (λ i → S₅.six (row-image F.zero x i) (row-image F.one x i) (row-image F.two x i)
      (row-image F.three x i) (row-image F.four x i) (row-image F.five x i))

pairValue : CofacePair → M.C³ .fst → MC.C⁵ .fst
pairValue p x = face₄ (outer p) .fst (face₃ (inner p) .fst x)

matrix-zero : (x : M.C³ .fst) → matrix x ≡ R⁵.0r
matrix-zero x =
  (λ i → S₅.six
    (S₅.five (sym (coface-pair p01 x) i) (sym (coface-pair p02 x) i)
      (sym (coface-pair p03 x) i) (sym (coface-pair p04 x) i) (sym (coface-pair p05 x) i))
    (S₅.five (pairValue p01 x) (sym (coface-pair p12 x) i)
      (sym (coface-pair p13 x) i) (sym (coface-pair p14 x) i) (sym (coface-pair p15 x) i))
    (S₅.five (pairValue p02 x) (pairValue p12 x)
      (sym (coface-pair p23 x) i) (sym (coface-pair p24 x) i) (sym (coface-pair p25 x) i))
    (S₅.five (pairValue p03 x) (pairValue p13 x) (pairValue p23 x)
      (sym (coface-pair p34 x) i) (sym (coface-pair p35 x) i))
    (S₅.five (pairValue p04 x) (pairValue p14 x) (pairValue p24 x) (pairValue p34 x)
      (sym (coface-pair p45 x) i))
    (S₅.five (pairValue p05 x) (pairValue p15 x) (pairValue p25 x) (pairValue p35 x) (pairValue p45 x)))
  ∙ PairedCancellation.fifteen-pairs-zero MC.C⁵ two-zero₅
      (pairValue p01 x) (pairValue p02 x) (pairValue p03 x) (pairValue p04 x) (pairValue p05 x)
      (pairValue p12 x) (pairValue p13 x) (pairValue p14 x) (pairValue p15 x)
      (pairValue p23 x) (pairValue p24 x) (pairValue p25 x)
      (pairValue p34 x) (pairValue p35 x) (pairValue p45 x)

differential-squared : (x : M.C³ .fst) → MC.boundary₄ (M.boundary₃ x) ≡ R⁵.0r
differential-squared x = expanded-differential x ∙ matrix-zero x
