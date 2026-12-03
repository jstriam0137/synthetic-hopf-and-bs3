{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayPrimitiveCofaces where

-- Uniform associated-graded coface formula on every actual tensor
-- monomial. Factor it canonically into binary Milnor generators,
-- treat each binary generator as primitive in its split slot, and
-- multiply. The actual coface agrees with this expression in the
-- genuine May quotient; its accumulated lower error is constructed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-refl; ≤-reflexive)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayCoproductFiltration as Coproduct
import HopfInvariantOne.Algebra.MayPrimitiveRemainder as Remainder
import HopfInvariantOne.Algebra.MayFilteredMap as BinaryMap
import HopfInvariantOne.Algebra.MayBinaryFactorization as Factorization
import HopfInvariantOne.Algebra.MayLeadingProduct as Leading
import HopfInvariantOne.Algebra.MayAssociatedGraded as G

module Target (arity : ℕ) where
  private
    module L = Leading.At arity
    module F = L.F
    module C = Coproduct.At arity
    module Rem = Remainder.At arity
    module R = F.R
  open L.Leading

  binary : (s : Fin arity) (j k : ℕ) → F.Filtered (suc (j + j)) .fst
  binary s j k = C.Frobenius.frobenius k (suc (j + j)) .fst (C.xi s (suc j))

  primitiveImage : (placement : MC.SlotImage (Fin arity)) (j k : ℕ)
    → L.Leading (j + j) (C.Powers.frobenius k (C.Images.interpretImage placement (suc j)))
  primitiveImage (MC.singleSlot s) j k .leading = binary s j k
  primitiveImage (MC.singleSlot s) j k .remainder = AbGroupStr.0g (F.Filtered (j + j) .snd)
  primitiveImage (MC.singleSlot s) j k .expansion = sym (R.+IdR (binary s j k .fst))
  primitiveImage (MC.splitSlot l r) j k .leading = AbGroupStr._+_ (F.Filtered (suc (j + j)) .snd)
    (binary l j k) (binary r j k)
  primitiveImage (MC.splitSlot l r) j k .remainder = Rem.binaryRemainder l r j k
  primitiveImage (MC.splitSlot l r) j k .expansion = Rem.binary-decomposition l r j k

module Coface (n : ℕ) (position : Fin (suc (suc n))) where
  private
    module Source = Filtration.Construction n
    module B = Factorization.Construction n
    module T = Target (suc n)
    module L = Leading.At (suc n)
    module F = Filtration.Construction (suc n)
    module Powers = CF.Powers F.Ring
    module Images = MC.SlotInterpretation (Fin (suc n))
    module R = F.R
    module Evaluation = BinaryMap.Evaluation n
    module Filtered = Coproduct.Coface n position
  open L.Leading

  cost : B.BinaryFactor → ℕ
  cost ((s , j) , k) = j + j

  value : B.BinaryFactor → F.Ring .fst
  value b = Full.face n position .fst (Source.P.monomial-value (B.factorMonomial b))

  binary-image : (s : Fin n) (j k : ℕ)
    → value ((s , j) , k)
      ≡ Powers.frobenius k (Images.interpretImage (Full.placement position s) (suc j))
  binary-image s j k = cong (Full.face n position .fst)
      (Evaluation.monomial-frobenius FCM.⟦ s , j ⟧ k)
    ∙ CF.HomPowers.preserves-frobenius (Full.face n position) k
        (Source.P.monomial-value FCM.⟦ s , j ⟧)

  generator : (b : B.BinaryFactor) → L.Leading (cost b) (value b)
  generator ((s , j) , k) = L.change-input (binary-image s j k)
    (T.primitiveImage (Full.placement position s) j k)

  module Words = L.Words B.BinaryFactor cost value generator

  totalWeight-agrees : (bs : List B.BinaryFactor) → Words.totalWeight bs ≡ B.sumCosts bs
  totalWeight-agrees [] = refl
  totalWeight-agrees (b ∷ bs) = cong (suc (cost b) +_) (totalWeight-agrees bs)

  leadingWord : (b : B.BinaryFactor) (bs : List B.BinaryFactor)
    → L.Leading (cost b + B.sumCosts bs) (Words.imageWord (b ∷ bs))
  leadingWord b bs = L.reweight (cong (cost b +_) (totalWeight-agrees bs)) (Words.nonempty b bs)

  imageWord-image : (bs : List B.BinaryFactor)
    → Words.imageWord bs ≡ Full.face n position .fst (Source.P.monomial-value (B.productFactors bs))
  imageWord-image [] = sym (IsCommRingHom.pres1 (Full.face n position .snd))
  imageWord-image (b ∷ bs) = cong (R._·_ (value b)) (imageWord-image bs)
    ∙ sym (IsCommRingHom.pres· (Full.face n position .snd)
        (Source.P.monomial-value (B.factorMonomial b)) (Source.P.monomial-value (B.productFactors bs)))

  imageWordFiltered : (bs : List B.BinaryFactor) → F.Filtered (B.sumCosts bs) .fst
  imageWordFiltered bs = Words.imageWord bs ,
    (cong (F.Level.discard (B.sumCosts bs) .fst)
      (imageWord-image bs ∙ sym (Filtered.Filtered.listImage-underlying bs))
     ∙ Filtered.Filtered.listImage bs .snd)

  primitiveWordFiltered : (bs : List B.BinaryFactor) → F.Filtered (B.sumCosts bs) .fst
  primitiveWordFiltered [] = F.unit
  primitiveWordFiltered (b ∷ bs) = Words.primitiveWord (b ∷ bs) ,
    (cong (F.Level.discard (B.sumCosts (b ∷ bs)) .fst) (sym (Words.primitive-image b bs))
      ∙ leadingWord b bs .leading .snd)

  word-quotient-equality : (bs : List B.BinaryFactor)
    → G.Quotient.class (B.sumCosts bs) (suc n) (imageWordFiltered bs)
      ≡ G.Quotient.class (B.sumCosts bs) (suc n) (primitiveWordFiltered bs)
  word-quotient-equality [] = cong (G.Quotient.class 0 (suc n))
    (kerGroup≡ (F.Level.discard 0) refl)
  word-quotient-equality (b ∷ bs) = cong (G.Quotient.class (B.sumCosts (b ∷ bs)) (suc n))
      (kerGroup≡ (F.Level.discard (B.sumCosts (b ∷ bs))) (Words.word-expansion b bs))
    ∙ cong (AbGroupStr._+_ (G.Gr (B.sumCosts (b ∷ bs)) (suc n) .snd)
        (G.Quotient.class (B.sumCosts (b ∷ bs)) (suc n) (primitiveWordFiltered (b ∷ bs))))
        (G.lower-class-zero (B.sumCosts (b ∷ bs)) (suc n) (leadingWord b bs .remainder))
    ∙ G.Quotient.Qg.+IdR (B.sumCosts (b ∷ bs)) (suc n) _

  private
    enlarge-transport : {u v : ℕ} (path : u ≡ v) (x : F.Filtered u .fst)
      → F.enlarge u v (≤-reflexive path) .fst x ≡ subst (λ w → F.Filtered w .fst) path x
    enlarge-transport {u} path = J
      (λ v path → (x : F.Filtered u .fst) → F.enlarge u v (≤-reflexive path) .fst x
        ≡ subst (λ w → F.Filtered w .fst) path x)
      (λ x → kerGroup≡ (F.Level.discard u) refl ∙ sym (substRefl {B = λ w → F.Filtered w .fst} x)) path

    enlarge-class-transport : {u v : ℕ} (path : u ≡ v) (x : F.Filtered u .fst)
      → G.Quotient.class v (suc n) (F.enlarge u v (≤-reflexive path) .fst x)
        ≡ subst (λ w → G.Gr w (suc n) .fst) path (G.Quotient.class u (suc n) x)
    enlarge-class-transport path x = cong (G.Quotient.class _ (suc n)) (enlarge-transport path x)
      ∙ sym (fromPathP (λ i → G.Quotient.class (path i) (suc n)
        (subst-filler (λ w → F.Filtered w .fst) path x i)))

  primitiveMonomial : (m : Source.W.M.Monomial) → F.Filtered (Source.W.weight m) .fst
  primitiveMonomial m = F.enlarge (B.sumCosts (B.binaryFactors m)) (Source.W.weight m)
    (≤-reflexive (B.weight-factorization m)) .fst (primitiveWordFiltered (B.binaryFactors m))

  primitiveMonomial-value : (m : Source.W.M.Monomial)
    → primitiveMonomial m .fst ≡ Words.primitiveWord (B.binaryFactors m)
  primitiveMonomial-value m with B.binaryFactors m
  ... | [] = refl
  ... | b ∷ bs = refl

  coface-on-monomial : (m : Source.W.M.Monomial)
    → G.face (Source.W.weight m) n position .fst (G.monomialClass n (Source.W.weight m) m ≤-refl)
      ≡ G.Quotient.class (Source.W.weight m) (suc n) (primitiveMonomial m)
  coface-on-monomial m = cong (G.Quotient.class (Source.W.weight m) (suc n))
      (kerGroup≡ (F.Level.discard (Source.W.weight m))
        (cong (λ z → Full.face n position .fst (Source.P.monomial-value z)) (sym (B.binary-factorization m))
          ∙ sym (imageWord-image (B.binaryFactors m))))
    ∙ enlarge-class-transport (B.weight-factorization m) (imageWordFiltered (B.binaryFactors m))
    ∙ cong (subst (λ w → G.Gr w (suc n) .fst) (B.weight-factorization m))
        (word-quotient-equality (B.binaryFactors m))
    ∙ sym (enlarge-class-transport (B.weight-factorization m) (primitiveWordFiltered (B.binaryFactors m)))
