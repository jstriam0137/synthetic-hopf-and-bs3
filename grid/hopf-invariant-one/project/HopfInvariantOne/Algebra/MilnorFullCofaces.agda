{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorFullCofaces where

-- Full coaugmented Milnor cofaces in every tensor arity, with the
-- cosimplicial identities proved from ordered output-slot trees.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupHom)
open import Cubical.Tactics.CommRingSolver
import Cubical.Algebra.CommRing.Polynomials.Typevariate.Base as P
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorConvolution as CV
import HopfInvariantOne.Algebra.MilnorDifferential as MD
import HopfInvariantOne.Algebra.CosimplicialDifferential as CD

C : ℕ → CommRing ℓ-zero
C n = M.TensorRing (F.Fin n)

A : ℕ → AbGroup ℓ-zero
A n = CommRing→AbGroup (C n)

two-zero : (n : ℕ)
  → CommRingStr._+_ (C n .snd) (CommRingStr.1r (C n .snd)) (CommRingStr.1r (C n .snd))
    ≡ CommRingStr.0r (C n .snd)
two-zero n = CP.two-zero (F.Fin n × ℕ)

-- Position zero inserts a unit at the left. Position one splits the
-- first factor. Later positions fix the first factor and recurse. The
-- final position consequently inserts a unit at the right.
placement : {n : ℕ} → F.Fin (suc (suc n)) → F.Fin n → MC.SlotImage (F.Fin (suc n))
placement F.zero s = MC.singleSlot (F.suc s)
placement (F.suc p) (F.suc s) = MC.mapSlotImage F.suc (placement p s)
placement (F.suc F.zero) F.zero = MC.splitSlot F.zero F.one
placement (F.suc (F.suc p)) F.zero = MC.singleSlot F.zero

module At (n : ℕ) = MD.SlotTrees (F.Fin n)

module Coface {n : ℕ} (p : F.Fin (suc (suc n))) =
  M.SlotEvaluation (C (suc n)) (P.constPolynomial BoolCR (F.Fin (suc n) × ℕ))
    (F.Fin n) (λ s → At.I.interpretImage (suc n) (placement p s))
    (λ s → At.I.unit-value (suc n) (placement p s))

face : (n : ℕ) → F.Fin (suc (suc n)) → CommRingHom (C n) (C (suc n))
face n p = Coface.hom p

additiveFace : (n : ℕ) → F.Fin (suc (suc n)) → AbGroupHom (A n) (A (suc n))
additiveFace n p = CP.additiveHom (face n p)

double-zero : (n : ℕ) (x : C n .fst)
  → CommRingStr._+_ (C n .snd) x x ≡ CommRingStr.0r (C n .snd)
double-zero n = CF.CharacteristicTwo.double-zero (C n) (two-zero n)

mapTree : {S T : Type₀} → (S → T) → MD.Tree S → MD.Tree T
mapTree f = MD.substituteTree (λ s → MD.leaf (f s))

mapWord : {S T : Type₀} → (S → T) → MD.Word S → MD.Word T
mapWord f (MD.last s) = MD.last (f s)
mapWord f (MD.cons s w) = MD.cons (f s) (mapWord f w)

private
  map-append : {S T : Type₀} (f : S → T) (v w : MD.Word S)
    → mapWord f (MD.append v w) ≡ MD.append (mapWord f v) (mapWord f w)
  map-append f (MD.last s) w = refl
  map-append f (MD.cons s v) w = cong (MD.cons (f s)) (map-append f v w)

flatten-map : {S T : Type₀} (f : S → T) (t : MD.Tree S)
  → MD.flatten (mapTree f t) ≡ mapWord f (MD.flatten t)
flatten-map f (MD.leaf s) = refl
flatten-map f (MD.branch t u) = cong₂ MD.append (flatten-map f t) (flatten-map f u)
  ∙ sym (map-append f (MD.flatten t) (MD.flatten u))

substitute-cong : {S T : Type₀} (f g : S → MD.Tree T)
  → ((s : S) → f s ≡ g s) → (t : MD.Tree S)
  → MD.substituteTree f t ≡ MD.substituteTree g t
substitute-cong f g pointwise (MD.leaf s) = pointwise s
substitute-cong f g pointwise (MD.branch t u) =
  cong₂ MD.branch (substitute-cong f g pointwise t) (substitute-cong f g pointwise u)

substitute-after-map : {S T U : Type₀} (f : S → T) (g : T → MD.Tree U) (t : MD.Tree S)
  → MD.substituteTree g (mapTree f t) ≡ MD.substituteTree (λ s → g (f s)) t
substitute-after-map f g (MD.leaf s) = refl
substitute-after-map f g (MD.branch t u) =
  cong₂ MD.branch (substitute-after-map f g t) (substitute-after-map f g u)

map-after-substitute : {S T U : Type₀} (f : T → U) (g : S → MD.Tree T) (t : MD.Tree S)
  → mapTree f (MD.substituteTree g t) ≡ MD.substituteTree (λ s → mapTree f (g s)) t
map-after-substitute f g (MD.leaf s) = refl
map-after-substitute f g (MD.branch t u) =
  cong₂ MD.branch (map-after-substitute f g t) (map-after-substitute f g u)

image-map : {S T : Type₀} (f : S → T) (i : MC.SlotImage S)
  → MD.imageTree (MC.mapSlotImage f i) ≡ mapTree f (MD.imageTree i)
image-map f (MC.singleSlot s) = refl
image-map f (MC.splitSlot l r) = refl

compositeTree : {n : ℕ} → F.Fin (suc (suc n)) → F.Fin (suc (suc (suc n)))
  → F.Fin n → MD.Tree (F.Fin (suc (suc n)))
compositeTree p q s = MD.substituteTree (λ t → MD.imageTree (placement q t))
  (MD.imageTree (placement p s))

zero-composite : {n : ℕ} (j : F.Fin (suc (suc n))) (s : F.Fin n)
  → compositeTree F.zero (F.suc j) s ≡ compositeTree j F.zero s
zero-composite j s = image-map F.suc (placement j s)

shift-composite : {n : ℕ} (p : F.Fin (suc (suc n))) (q : F.Fin (suc (suc (suc n))))
  (s : F.Fin n)
  → compositeTree (F.suc p) (F.suc q) (F.suc s) ≡ mapTree F.suc (compositeTree p q s)
shift-composite p q s =
  cong (MD.substituteTree (λ t → MD.imageTree (placement (F.suc q) t)))
    (image-map F.suc (placement p s))
  ∙ substitute-after-map F.suc (λ t → MD.imageTree (placement (F.suc q) t))
      (MD.imageTree (placement p s))
  ∙ substitute-cong
      (λ t → MD.imageTree (placement (F.suc q) (F.suc t)))
      (λ t → mapTree F.suc (MD.imageTree (placement q t)))
      (λ t → image-map F.suc (placement q t)) (MD.imageTree (placement p s))
  ∙ sym (map-after-substitute F.suc (λ t → MD.imageTree (placement q t))
      (MD.imageTree (placement p s)))

-- The uniform combinatorial cosimplicial identity. Its only nontrivial
-- recursive case removes the common leading unchanged tensor slot.
same-output-slots : {n : ℕ} (i j : F.Fin (suc (suc n))) → F.toℕ i ≤ F.toℕ j
  → (s : F.Fin n)
  → MD.flatten (compositeTree i (F.suc j) s)
    ≡ MD.flatten (compositeTree j (F.weakenFin i) s)
same-output-slots F.zero j order s = cong MD.flatten (zero-composite j s)
same-output-slots (F.suc i) F.zero order s = Empty.rec (¬-<-zero order)
same-output-slots (F.suc F.zero) (F.suc F.zero) order F.zero = refl
same-output-slots (F.suc F.zero) (F.suc (F.suc j)) order F.zero = refl
same-output-slots (F.suc (F.suc i)) (F.suc F.zero) order F.zero =
  Empty.rec (¬-<-zero (pred-≤-pred order))
same-output-slots (F.suc (F.suc i)) (F.suc (F.suc j)) order F.zero = refl
same-output-slots (F.suc i) (F.suc j) order (F.suc s) =
  cong MD.flatten (shift-composite i (F.suc j) s)
  ∙ flatten-map F.suc (compositeTree i (F.suc j) s)
  ∙ cong (mapWord F.suc) (same-output-slots i j (pred-≤-pred order) s)
  ∙ sym (flatten-map F.suc (compositeTree j (F.weakenFin i) s))
  ∙ sym (cong MD.flatten (shift-composite j (F.weakenFin i) s))

face-tree : (n : ℕ) (p : F.Fin (suc (suc n))) (s : F.Fin n) (k : ℕ)
  → face n p .fst (At.T.ξ n s k)
    ≡ At.E.treeValue (suc n) (MD.imageTree (placement p s)) k
face-tree n p s k = Coface.ξ-image p s k ∙ At.image-value (suc n) (placement p s) k

module Naturality (n : ℕ) (q : F.Fin (suc (suc (suc n)))) =
  CV.Morphism (C (suc n)) (C (suc (suc n))) (two-zero (suc n)) (two-zero (suc (suc n)))
    (face (suc n) q)

tree-image : (n : ℕ) (q : F.Fin (suc (suc (suc n))))
  (t : MD.Tree (F.Fin (suc n))) (k : ℕ)
  → face (suc n) q .fst (At.E.treeValue (suc n) t k)
    ≡ At.E.treeValue (suc (suc n))
      (MD.substituteTree (λ s → MD.imageTree (placement q s)) t) k
tree-image n q (MD.leaf s) k = face-tree (suc n) q s k
tree-image n q (MD.branch t u) k = Naturality.convolution-image n q
  (At.E.treeValue (suc n) t) (At.E.treeValue (suc n) u) k
  ∙ At.E.G.convolution-cong (suc (suc n))
    (λ i → face (suc n) q .fst (At.E.treeValue (suc n) t i))
    (λ i → face (suc n) q .fst (At.E.treeValue (suc n) u i))
    (At.E.treeValue (suc (suc n)) (MD.substituteTree (λ s → MD.imageTree (placement q s)) t))
    (At.E.treeValue (suc (suc n)) (MD.substituteTree (λ s → MD.imageTree (placement q s)) u))
    (tree-image n q t) (tree-image n q u) k

composite-image : (n : ℕ) (p : F.Fin (suc (suc n))) (q : F.Fin (suc (suc (suc n))))
  (s : F.Fin n) (k : ℕ)
  → face (suc n) q .fst (face n p .fst (At.T.ξ n s k))
    ≡ At.E.treeValue (suc (suc n)) (compositeTree p q s) k
composite-image n p q s k = cong (face (suc n) q .fst) (face-tree n p s k)
  ∙ tree-image n q (MD.imageTree (placement p s)) k

generator-identity : (n : ℕ) (i j : F.Fin (suc (suc n))) → F.toℕ i ≤ F.toℕ j
  → (s : F.Fin n) (k : ℕ)
  → face (suc n) (F.suc j) .fst (face n i .fst (At.T.ξ n s k))
    ≡ face (suc n) (F.weakenFin i) .fst (face n j .fst (At.T.ξ n s k))
generator-identity n i j order s k = composite-image n i (F.suc j) s k
  ∙ At.E.same-leaves (suc (suc n)) (compositeTree i (F.suc j) s)
      (compositeTree j (F.weakenFin i) s) (same-output-slots i j order s) k
  ∙ sym (composite-image n j (F.weakenFin i) s k)

-- Every cosimplicial identity now holds on every source polynomial,
-- uniformly in the tensor arity and the generator index.
cosimplicial : (n : ℕ) (i j : F.Fin (suc (suc n))) → F.toℕ i ≤ F.toℕ j
  → (x : C n .fst)
  → face (suc n) (F.suc j) .fst (face n i .fst x)
    ≡ face (suc n) (F.weakenFin i) .fst (face n j .fst x)
cosimplicial n i j order = CP.hom-agreement f g
  (λ b → coefficient-image f b ∙ sym (coefficient-image g b))
  (λ { (s , k) → generator-identity n i j order s (suc k) })
  where
  f = face (suc n) (F.suc j) ∘cr face n i
  g = face (suc n) (F.weakenFin i) ∘cr face n j
  coefficient-image : (h : CommRingHom (C n) (C (suc (suc n)))) (b : Bool)
    → h .fst (CP.Polynomial.const b) ≡ CP.Polynomial.const b
  coefficient-image h false = IsCommRingHom.pres0 (h .snd)
  coefficient-image h true = IsCommRingHom.pres1 (h .snd)

cofaces : CD.Cofaces A
cofaces .CD.Cofaces.face = additiveFace
cofaces .CD.Cofaces.cosimplicial = cosimplicial

module Differential = CD.Differential A cofaces double-zero

-- The full unnormalized cobar differential and its uniform square-zero
-- law. Both are induced by actual polynomial substitution cofaces.
d : (n : ℕ) → AbGroupHom (A n) (A (suc n))
d = Differential.d

d-squared : (n : ℕ) (x : C n .fst)
  → d (suc n) .fst (d n .fst x) ≡ CommRingStr.0r (C (suc (suc n)) .snd)
d-squared = Differential.d-squared

private
  cases₃ : {P : F.Fin 3 → Type₀} → P F.zero → P F.one → P F.two → (s : F.Fin 3) → P s
  cases₃ p q r F.zero = p
  cases₃ p q r F.one = q
  cases₃ p q r F.two = r

  cases₄ : {P : F.Fin 4 → Type₀} → P F.zero → P F.one → P F.two → P F.three
    → (s : F.Fin 4) → P s
  cases₄ p q r t F.zero = p
  cases₄ p q r t F.one = q
  cases₄ p q r t F.two = r
  cases₄ p q r t F.three = t

placement₃-agrees : (p : F.Fin 5) (s : F.Fin 3) → placement p s ≡ MD.placement₃ p s
placement₃-agrees F.zero = cases₃ refl refl refl
placement₃-agrees F.one = cases₃ refl refl refl
placement₃-agrees F.two = cases₃ refl refl refl
placement₃-agrees F.three = cases₃ refl refl refl
placement₃-agrees F.four = cases₃ refl refl refl

placement₄-agrees : (p : F.Fin 6) (s : F.Fin 4) → placement p s ≡ MD.placement₄ p s
placement₄-agrees F.zero = cases₄ refl refl refl refl
placement₄-agrees F.one = cases₄ refl refl refl refl
placement₄-agrees F.two = cases₄ refl refl refl refl
placement₄-agrees F.three = cases₄ refl refl refl refl
placement₄-agrees F.four = cases₄ refl refl refl refl
placement₄-agrees F.five = cases₄ refl refl refl refl

private
  coefficient-image : {n m : ℕ} (h : CommRingHom (C n) (C m)) (b : Bool)
    → h .fst (CP.Polynomial.const b) ≡ CP.Polynomial.const b
  coefficient-image h false = IsCommRingHom.pres0 (h .snd)
  coefficient-image h true = IsCommRingHom.pres1 (h .snd)

face₃-agrees : (p : F.Fin 5) (x : C 3 .fst) → face 3 p .fst x ≡ MD.face₃ p .fst x
face₃-agrees p = CP.hom-agreement (face 3 p) (MD.face₃ p)
  (λ b → coefficient-image (face 3 p) b ∙ sym (coefficient-image (MD.face₃ p) b))
  (λ { (s , k) → Coface.ξ-image p s (suc k)
    ∙ cong (λ z → At.I.interpretImage 4 z (suc k)) (placement₃-agrees p s)
    ∙ sym (MD.face₃-generator p s (suc k)) })

face₄-agrees : (p : F.Fin 6) (x : C 4 .fst) → face 4 p .fst x ≡ MD.face₄ p .fst x
face₄-agrees p = CP.hom-agreement (face 4 p) (MD.face₄ p)
  (λ b → coefficient-image (face 4 p) b ∙ sym (coefficient-image (MD.face₄ p) b))
  (λ { (s , k) → Coface.ξ-image p s (suc k)
    ∙ cong (λ z → At.I.interpretImage 5 z (suc k)) (placement₄-agrees p s)
    ∙ sym (MD.face₄-generator p s (suc k)) })

module Regroup {ℓ} (R : CommRing ℓ) where
  open CommRingStr (R .snd)

  five : (a b c d e : R .fst)
    → a + (b + (c + (d + (e + 0r)))) ≡ a + b + c + d + e
  five a b c d e = solve! R

  six : (a b c d e f : R .fst)
    → a + (b + (c + (d + (e + (f + 0r))))) ≡ a + b + c + d + e + f
  six a b c d e f = solve! R

-- The uniformly constructed complex agrees with the exact maps used
-- in the checked degree-49 separator and nonzero cohomology class.
d₃-agrees : (x : C 3 .fst) → d 3 .fst x ≡ M.boundary₃ x
d₃-agrees x = CD.Summation.sum-cong (A 4) 5
  (λ p → face 3 p .fst x) (λ p → MD.face₃ p .fst x) (λ p → face₃-agrees p x)
  ∙ Regroup.five (C 4) (MD.face₃ F.zero .fst x) (MD.face₃ F.one .fst x)
      (MD.face₃ F.two .fst x) (MD.face₃ F.three .fst x) (MD.face₃ F.four .fst x)
  ∙ sym (MD.boundary₃-as-sum x)

d₄-agrees : (x : C 4 .fst) → d 4 .fst x ≡ MC.boundary₄ x
d₄-agrees x = CD.Summation.sum-cong (A 5) 6
  (λ p → face 4 p .fst x) (λ p → MD.face₄ p .fst x) (λ p → face₄-agrees p x)
  ∙ Regroup.six (C 5) (MD.face₄ F.zero .fst x) (MD.face₄ F.one .fst x)
      (MD.face₄ F.two .fst x) (MD.face₄ F.three .fst x) (MD.face₄ F.four .fst x)
      (MD.face₄ F.five .fst x)
