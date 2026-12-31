{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimaryPowerComparison where

-- A cartesian multiplication square identifies both the finite layers
-- A[p^k] and the entire p-primary subgroup. The homomorphism in each
-- case is simply the restriction of the given map.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Reflects)
open import MultipleLift using (Divides)
import TorsionLifts
import PowerTorsion
open IsGroupHom

module Along {A B : Group₀} (p : ℕ) (f : GroupHom A B) (d : Divides p f) (r : Reflects p f) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)

  abstract
    lift-power : (k : ℕ) → Divides (p ^ k) f
    lift-power zero x y e = T.∣ x , X.·IdR x , sym e ∙ Y.·IdR y ∣₁
    lift-power (suc k) = TorsionLifts.combine f p (p ^ k) d (lift-power k)

    reflect : (k : ℕ) → Reflects (p ^ k) f
    reflect zero x e _ = sym (X.·IdR x) ∙ e
    reflect (suc k) x e h = reflect k x
      (r _ (sym (multiply A x p (p ^ k)) ∙ e)
        (homPresℤ· f x (pos (p ^ k)) ∙ cong (pos (p ^ k) ℤ[ B ]·_) h ∙ rUnitℤ· B _)) h

  module AtPower (ca : Comm A) (cb : Comm B) (k : ℕ) where
    module L = Torsion A ca (p ^ k)
    module M = Torsion B cb (p ^ k)
    private
      bij : BijectionIso L.group M.group
      BijectionIso.fun bij = At.restriction ca cb f (p ^ k)
      BijectionIso.inj bij x e = kerGroup≡ L.scale (reflect k (fst x) (snd x) (cong fst e))
      BijectionIso.surj bij y = T.map (λ { (v , q , h) → (v , q) , kerGroup≡ M.scale h })
        (TorsionLifts.lift f (p ^ k) (lift-power k) (fst y) (snd y))
    equivalence : GroupEquiv L.group M.group
    equivalence = BijectionIsoToGroupEquiv bij

    computes : (x : fst L.group) → fst (fst (fst equivalence) x) ≡ fst f (fst x)
    computes x = refl

  module Primary (ca : Comm A) (cb : Comm B) where
    module L = PowerTorsion.At {A} ca p
    module M = PowerTorsion.At {B} cb p
    private
      bij : BijectionIso L.group M.group
      BijectionIso.fun bij = (λ x → fst f (fst x) , T.map
        (λ { (k , t) → k , send {n = p ^ k} f (fst x) t }) (snd x)) ,
        makeIsGroupHom (λ x y → Σ≡Prop (λ _ → T.squash₁) (pres· (snd f) (fst x) (fst y)))
      BijectionIso.inj bij x e = Σ≡Prop (λ _ → T.squash₁)
        (T.rec (X.is-set _ _) (λ { (k , t) → reflect k (fst x) t (cong fst e) }) (snd x))
      BijectionIso.surj bij y = T.rec T.squash₁ (λ { (k , t) → T.map
        (λ { (v , q , h) → (v , T.∣ k , q ∣₁) , Σ≡Prop (λ _ → T.squash₁) h })
        (TorsionLifts.lift f (p ^ k) (lift-power k) (fst y) t) }) (snd y)

    equivalence : GroupEquiv L.group M.group
    equivalence = BijectionIsoToGroupEquiv bij

    computes : (x : fst L.group) → fst (fst (fst equivalence) x) ≡ fst f (fst x)
    computes x = refl
