{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreJamesGysin where

-- The circle bundle over ΩS³ restricts to S³ over the first James
-- stage. Freudenthal thus kills degree two on the total space. In
-- degree ten, Gysin lifts every class to ΩS³, and the formula for
-- the fifth divided power then gives exponent dividing five.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelΠ)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd; Σ-cong-equiv-fst)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; gen₁-by)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (toSusp; congSuspIso)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (coHomPointedElim)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.Gysin using (module Gysin)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L; circle; module CP; line; total)
open import StemSeven.ProjectiveApproximation using (on-unit)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.JamesPowers using (mul; fifth)
open import StemSeven.WordCoordinates

private
  σ = toSusp (S₊∙ 2)
  P : L → Type₀
  P x = pt BT ≡ b x
  pole = σ (ptSn 2)
  over : b pole ≡ pt BT
  over = on-unit (ptSn 2) ∙ cong (CP.classifier 1) (retEq line (pt (CP.HP∙ 1)))

  H = Σ[ x ∈ S₊ 2 ] P (σ x)
  chart : H ≃ S₊ 3
  chart = compEquiv (Σ-cong-equiv-snd (λ x → compPathrEquiv (on-unit x)))
    (compEquiv (Σ-cong-equiv-fst {B = CP.principal 1} (invEquiv line)) (total 1))
  h₀ : H
  h₀ = ptSn 2 , sym over
  h : H → R
  h (x , p) = σ x , p

  abstract
    constant : (f : R → coHomK 2) → f (h h₀) ≡ 0ₖ 2 → f ≡ (λ _ → 0ₖ 2)
    constant f e = funExt λ { (x , p) → funExt⁻ (funExt⁻ sections x) p }
      where
      conn : isConnected 4 H
      conn = isConnectedRetractFromIso 4 (equivToIso chart) (sphereConnected 3)
      on-H : (z : H) → f (h z) ≡ 0ₖ 2
      on-H z = cong (T.rec (T.isOfHLevelTrunc 4) (λ t → f (h t)))
        (isContr→isProp conn T.∣ z ∣ₕ T.∣ h₀ ∣ₕ) ∙ e
      sections : (λ x p → f (x , p)) ≡ (λ (x : L) (p : P x) → 0ₖ 2)
      sections = isoFunInjective (elim.isIsoPrecompose σ 4 (λ x →
        (P x → coHomK 2) , isOfHLevelΠ 4 (λ _ → T.isOfHLevelTrunc 4))
        (isConnectedσ 1 (sphereConnected 2))) _ _
        (funExt λ x → funExt λ p → on-H (x , p))

  paths : (x y : L) → ST.∥ x ≡ y ∥₂
  paths x y = Iso.inv T.setTruncTrunc2Iso (fst (isConnectedPath 2 connected x y))
  fibre : Iso (P pole) (S₊ 1)
  fibre = equivToIso (compEquiv (compPathrEquiv over) circle)

module Bundle = Gysin (L , pole) P paths 2 (congSuspIso fibre) refl

class₅ : coHom 10 R
class₅ = coHomFun 10 fst D₅

abstract
  second : (a : coHom 2 R) → a ≡ 0ₕ 2
  second = coHomPointedElim 1 (h h₀) (λ _ → ST.squash₂ _ _)
    (λ f e → cong ST.∣_∣₂ (constant f e))

  killed : mul 5 class₅ ≡ 0ₕ 10
  killed = sym (homPresℤ· (coHomMorph 10 (fst {B = P})) D₅ (pos 5))
    ∙ cong (coHomFun 10 (fst {B = P})) (sym (fifth (fst encode)))
    ∙ cong (_⌣ coHomFun 8 (fst {B = P}) D₄) (second (coHomFun 2 fst D₁))
    ∙ 0ₕ-⌣ 2 8 _

  generator : (x : coHom 10 R) → PT.∥ Σ[ k ∈ ℤ ]
    x ≡ k ℤ[ coHomGr 10 R ]· class₅ ∥₁
  generator x = PT.map (λ { (y , p) → fst (gen y) ,
    (sym p ∙ cong (coHomFun 10 (fst {B = P})) (snd (gen y))
     ∙ homPresℤ· (Bundle.p-hom 10) D₅ (fst (gen y))) })
    (Bundle.KerSusp∘ϕ⊂Im-p 8 x (ninth _))
    where
    gen : gen₁-by (coHomGr 10 L) D₅
    gen = generated 10 D₅ tenth

  annihilate : (x : coHom 10 R) → pos 5 ℤ[ coHomGr 10 R ]· x ≡ 0ₕ 10
  annihilate x = PT.rec (ST.squash₂ _ _) (λ { (k , eq) →
    cong (mul 5) eq ∙ homPresℤ· (multₗHom (coHomGroup 10 R) (pos 5)) class₅ k
    ∙ cong (k ℤ[ coHomGr 10 R ]·_) killed ∙ rUnitℤ· (coHomGr 10 R) k }) (generator x)
