{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenThirdWitness where

-- The third James obstruction on S⁶ survives its ambiguity from
-- π₂₂S¹³, since the latter has exponent two. This constructs a
-- class on S⁷ whose 64-fold multiple still does not desuspend.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (inverse; two)
open import ThreeByThree using (send; Period)
open import SevenFibreHopf using (module Source; module Target)
open import SevenRestriction using (encode; u; letter; one)
open import FourteenthSixDescent using (A₆; A₇; E₆)
import FourteenthSixDescent as J
import JamesCupLift
import SixthFibre
import SixthMooreClass as M
import NineClassification as N
open IsGroupHom
open ST using (∣_∣₂)

private
  module Cup = JamesCupLift.At 4
  module V = GroupStr (snd A₇)
  F₂ = ℤGroup/ 2
  bit : (x : fst F₂) → Period 2 F₂ x
  bit = ℤ/2-elim {A = Period 2 F₂} refl refl
  L = π'Gr 20 (Ω (S₊∙ 13))
  abstract
    nine : (x : fst (Stem.G 9 2)) → Period 2 (Stem.G 9 2) x
    nine x = T.rec (ST.squash₂ _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ Stem.G 9 2 ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 2)

    loops : (v : fst L) → Period 2 L v
    loops v = cong (pos 2 ℤ[ L ]·_) (sym (Iso.ret (fst (Target.adj 20)) v))
      ∙ send {n = 2} (Target.down 20) _ (nine (fst (Target.up 20) v))

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module G; module F)
  open J.At h p using (Middle; project; out; include; obstruction; module R)
  private
    module X = GroupStr (snd Middle)
    module Y = GroupStr (snd R.H)

    abstract
      square : (x : fst A₆) → fst E₆ x ≡ fst project (fst include x)
      square = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ∣_∣₂ (bot□ {A = S₊∙ 6} 19 f)
        ∙ cong (fst (Source.up 19)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      ambiguity : (x : fst Middle) → isInKer project x → Period 2 Middle x
      ambiguity x e = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ Middle ]·_) (sym t)
        ∙ send {n = 2} (F.B→fib 19) v (loops v) })
        (F.Ker-fib→A⊂Im-B→fib 19 x
          (isoFunInjective (fst (Source.adj 19)) _ _ (e ∙ sym (pres1 (snd (Source.up 19))))))

      zero : (x : fst Middle) → isInKer project x → isInKer out x
      zero x e = sym (snd (two 1) R.H y (obstruction y))
        ∙ cong (pos 2 ℤ[ R.H ]·_) (send {n = 2} out x (ambiguity x e)) ∙ rUnitℤ· R.H (pos 2)
        where y : fst R.H
              y = fst out x

      descends : (x : fst Middle) → isInIm E₆ (fst project x) → isInKer out x
      descends x = T.rec (ST.squash₂ _ _) λ { (z , q) →
        let a = fst include z
            r = sym (square z) ∙ q
            l = G.Im-A→B⊂Ker-B→fib 18 a T.∣ z , refl ∣₁ in
        sym (Y.·IdR _) ∙ cong (fst out x Y.·_) (sym (presinv (snd out) a
          ∙ cong Y.inv l ∙ GroupTheory.inv1g R.H))
          ∙ sym (pres· (snd out) x (X.inv a))
          ∙ zero (x X.· X.inv a) (pres· (snd project) x (X.inv a)
            ∙ cong (fst project x V.·_) (presinv (snd project) a ∙ cong V.inv r)
            ∙ V.·InvR _) }

  abstract
    kernel-two : (x : fst A₆) → isInKer E₆ x → Period 2 Middle (fst include x)
    kernel-two x p = ambiguity _ (sym (square x) ∙ p)

    outside : (x : fst Middle) → ¬ isInKer out x →
      ¬ isInIm E₆ (pos 64 ℤ[ A₇ ]· fst project x)
    outside x nz p = nz (sym (snd (inverse 3 64 1 21 refl) R.H y (obstruction y))
      ∙ cong (pos 1 ℤ[ R.H ]·_) (sym (homPresℤ· out x (pos 64))
        ∙ descends _ (subst (isInIm E₆) (sym (homPresℤ· project x (pos 64))) p))
      ∙ rUnitℤ· R.H (pos 1))
      where y : fst R.H
            y = fst out x

abstract
  witness : T.∥ Σ[ x ∈ fst A₇ ] (¬ isInIm E₆ (pos 64 ℤ[ A₇ ]· x)) ∥₁
  witness = T.rec T.squash₁ (λ { (h , p) → T.map
    (λ { (x , nz) → fst (J.At.project h p) x , At.outside h p x nz })
    (M.At.witness h p) }) (Cup.extension encode one u letter)
