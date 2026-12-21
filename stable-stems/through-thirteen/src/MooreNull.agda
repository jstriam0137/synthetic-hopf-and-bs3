{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreNull where

-- For every presentation of the attaching and suspended coextension
-- classes, the right nullhomotopies, taken up to homotopy, correspond
-- bijectively to the complements in π₁₂(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; isPropIsEquiv; compEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso; invIso)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.HLevels using (isSetΣSndProp)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HopfLiftDesuspension using (lift-over-sphere; suspend-composite-at)
open import SuspendedClasses using (normalize)
open import SuspendedEtaChain using (η₃)
open import LowMooreSource using (K; ν′; Coextension)
open import LowMooreAdjoint using (S; s)
open import LowMooreAttach using (Extension)
open import LowClassification using (eleven-two; eleven-three)
open import NineGeometric using (A)
open import NineGeometricKernel using (b; E; survives)
open import NineDetector using (Choice; two)
open import NinthSelector using (outside-prop)
open import MooreCoextension using (suspended; witnessed)
open import ComponentEvaluation using (doubleton)
import MooreEvaluation as Evaluation
import CoextensionTranslation

private
  module X = GroupStr (snd A)
  Y = S₊∙ 3

  opaque
    hopf : (x : π' 11 (S₊∙ 2)) →
      T.∥ Σ[ u ∈ (S₊∙ 11 →∙ Y) ] ∣ η₃ ∘∙ s u ∣₂ ≡ fst E x ∥₁
    hopf = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      let u , p = lift-over-sphere 8 f in T.∣ u , cong ∣_∣₂
        (cong (η₃ ∘∙_) (normalize 10 u) ∙ sym (suspend-composite-at 2 10 HopfMap u)) ∙
        cong (fst E) (cong ∣_∣₂ p) ∣₁

setChoice : isSet Choice
setChoice = isSetΣSndProp X.is-set outside-prop

module At (a : Extension η₃ ν′) (w : S₊∙ 10 →∙ S K) (mark : ∣ w ∣₂ ≡ suspended) where
  open Extension a
  module C = CoextensionTranslation.Over t w
  module M = Evaluation.At a
  Null = C.Null
  Classes = ST.∥ Null ∥₂

  opaque
    exists : T.∥ Null ∥₁
    exists = Iso.fun ST.PathIdTrunc₀Iso (T.rec (ST.squash₂ _ _) (λ { (v , p) →
      cong (ST.map (t ∘∙_)) (mark ∙ sym p) ∙ right (Coextension.v v) }) witnessed)

    projects : (q : Null) → M.Lifts ∣ C.liftMap q ∣₂
    projects q = T.map (λ { (v , p) → v , cong ∣_∣₂ (C.projects q)
      ∙ cong (ST.map s) (mark ∙ sym p) }) witnessed

  value : Classes → Choice
  value = ST.rec setChoice λ q → M.choose ∣ C.liftMap q ∣₂ (projects q)

  opaque
    translate : (q : Null) (r : C.Loop) →
      fst (value ∣ q ∙ r ∣₂) ≡ fst (value ∣ q ∣₂) X.· ∣ η₃ ∘∙ s (C.R.map r) ∣₂
    translate q r = cong (fst M.read) (cong ∣_∣₂ (C.translate q r))
      ∙ IsGroupHom.pres· (snd M.read) ∣ C.liftMap q ∣₂ ∣ C.C.quotient ∘∙ C.R.map r ∣₂
      ∙ cong (fst (value ∣ q ∣₂) X.·_) (M.on-bottom (C.R.map r))

  private
    number : Null → Fin 2 ≃ Classes
    number q = compEquiv (fst eleven-three) (isoToEquiv (ST.setTruncIso
      (compIso (invIso C.R.comparison) (equivToIso (compPathlEquiv q)))))

    opaque
      different : (q : Null) (u : S₊∙ 11 →∙ Y) → ∣ η₃ ∘∙ s u ∣₂ ≡ b →
        ¬ (value ∣ q ∣₂ ≡ value ∣ q ∙ Iso.inv C.R.comparison u ∣₂)
      different q u p path = survives (GroupTheory.·CancelL A x
        (sym (translate q r ∙ cong (x X.·_)
          (cong (λ h → ∣ η₃ ∘∙ s h ∣₂) (Iso.sec C.R.comparison u) ∙ p))
          ∙ sym (cong fst path) ∙ sym (X.·IdR x)))
        where
        x : fst A
        x = fst (value ∣ q ∣₂)
        r : C.Loop
        r = Iso.inv C.R.comparison u

  opaque
    bij : isEquiv value
    bij = T.rec2 (isPropIsEquiv _) (λ q → λ { (u , p) →
      doubleton ST.squash₂ setChoice T.∣ number q ∣₁ two value
        ∣ q ∣₂ ∣ q ∙ Iso.inv C.R.comparison u ∣₂ (different q u p) })
      exists (hopf (fst (fst eleven-two) (1 , tt)))

  equivalence : Classes ≃ Choice
  equivalence = value , bij
