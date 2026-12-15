{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthStem where

-- The first three orders, the remaining extension, and products in
-- degree nine of the sphere spectrum. No choice of James map is needed
-- for the orders or the marked alternatives.
open import Cubical.Foundations.Prelude hiding (lower; Lift)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Functions.Embedding using (isEmbedding→Inj)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (≃-×; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.FiniteFamilyBound using (Bound; surjection-bound)
open import NineJamesFour using (C₂)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import NineCellExponent public using (exponent)
open import NineGeometric public using (A; target)
open import NineGeometricKernel public using (E; b; survives; twice; faithful; lower)
open import NineJamesCases public using (Cases; Together; Split; Cyclic; SplitCharts; CyclicCharts; transfer)
import NineJamesCases as Cases₉
import NineJamesBound as Upper
import StemSeven.RimRunJames as Pairs
import NextTargets as Next
import JamesTest
import NineSpectrumCone
import NineSpectrum
import NineGeometricCover
import NineGeometricDescent

module Spectrum = NineSpectrum
module Products = NineSpectrumCone
module ThirdCell = NineGeometricCover

module James (h : JamesTest.James) (p : JamesTest.Agreement h) where
  open NineGeometric.On h p public using (H; realizes)
  open Upper.On h p 8 exponent public using (exact; double; fourth; four; image-two)
  open Cases₉.On h p 8 exponent public using (module Lift) renaming (double to alternatives)

abstract
  upper : Bound 4 (fst A)
  upper = Upper.bound 8 exponent

  fourth : Exponent 4 A
  fourth = T.rec (isPropΠ λ _ → S.squash₂ _ _) (λ { (h , p) → James.fourth h p }) Pairs.extension

  twelve-three : T.∥ Fin 4 ≃ fst A ∥₁
  twelve-three = T.map (λ { (f , i) → f , finite-equivalence S.squash₂ upper f
    (λ {u} {v} → isEmbedding→Inj i u v) }) lower

  twelve-two : T.∥ Fin 4 ≃ fst (π'Gr 11 (S₊∙ 2)) ∥₁
  twelve-two = T.map (λ e → compEquiv e (fst Next.twelve-two)) twelve-three

  thirteen-four : T.∥ Fin 8 ≃ fst (π'Gr 12 (S₊∙ 4)) ∥₁
  thirteen-four = T.map (λ e → compEquiv (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {4})))
    (compEquiv (≃-× (idEquiv (Fin 2)) e) (fst Next.thirteen-four))) twelve-three

  classify : Cases
  classify = Cases₉.classify 8 exponent

  together : Together
  together = transfer classify

-- In the cyclic case b must be twice a generator. In the split case
-- b is nonzero and all doubles vanish. MuClassification proves indivisibility.
Indivisible : Type₀
Indivisible = (x : fst A) → ¬ (pos 2 ℤ[ A ]· x ≡ b)

abstract
  split : Indivisible → T.∥ SplitCharts ∥₁
  split obs = resolve together
    where
    resolve : Together → T.∥ SplitCharts ∥₁
    resolve (inl s) = s
    resolve (inr c) = T.rec T.squash₁ (λ a →
      let e = Cases₉.Charts.twelve-three a in
      Empty.rec (obs (fst (fst e) (1 , tt))
        (sym (homPresℤ· (GroupEquiv→GroupHom e) (1 , tt) (pos 2)) ∙ Cases₉.Charts.mark a))) c

  indivisible : T.∥ SplitCharts ∥₁ → Indivisible
  indivisible s x p = T.rec Empty.isProp⊥ (λ a → survives (sym p ∙
    Cases₉.M.exponent (Cases₉.Charts.twelve-three a , Cases₉.Charts.mark a) x)) s

-- This descent only needs the order of the source. It applies before
-- we know which of the two extensions occurs.
module Five where
  open NineGeometricDescent.Five public using (A₄; A₅; E₄; onto)
  open IsGroupHom
  private
    j = fst Next.thirteen-four
    q = GroupEquiv→GroupHom Next.thirteen-four
    P = DirProd C₂ A

    abstract
      eight : Bound 8 (fst A₄)
      eight _ f = T.map (λ e → (λ i → invEq e (f i)) , λ i k p →
        sym (secEq e (f i)) ∙ cong (fst e) p ∙ secEq e (f k)) thirteen-four

      period : Exponent 4 P
      period (c , x) = ≡-× (four-two c) (fourth x)
        where
        four-two : Exponent 4 C₂
        four-two = ℤ/2-elim {A = λ i → pos 4 ℤ[ C₂ ]· i ≡ (0 , tt)} refl refl

  abstract
    bound : Bound 8 (fst A₅)
    bound = surjection-bound (fst E₄) onto eight

    four-sphere : Exponent 4 A₄
    four-sphere x = cong (pos 4 ℤ[ A₄ ]·_) (sym (secEq j x))
      ∙ sym (homPresℤ· q (invEq j x) (pos 4))
      ∙ cong (fst q) (period (invEq j x)) ∙ pres1 (snd q)

    five-sphere : Exponent 4 A₅
    five-sphere x = T.rec (S.squash₂ _ _) (λ { (v , p) →
      cong (pos 4 ℤ[ A₅ ]·_) (sym p) ∙ sym (homPresℤ· E₄ v (pos 4))
        ∙ cong (fst E₄) (four-sphere v) ∙ pres1 (snd E₄) }) (onto x)
