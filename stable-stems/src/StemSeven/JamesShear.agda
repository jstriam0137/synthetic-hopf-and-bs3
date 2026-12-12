{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesShear where

-- The evaluation fibration at the identity of S².  Its fibre is
-- the pointed mapping space based at id.  Translating the twofold
-- loop space identifies the relevant obstruction group with π₄ S².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.HLevels using (isProp→isOfHLevelSuc)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
open import Cubical.Data.Int using (ℤ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereElim)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.Pi3S2 using (π₂S³-gen-by-HopfMap)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfLiftDesuspension using (lift-four-through-Hopf)
open import SuspendedEtaChain using (η₃; classify₄₃)
import HopfKernel.Brunerie as EHP

module W = EHP.Critical 0
S = S₊∙ 2
End : Pointed₀
End = (S₊ 2 → S₊ 2) , idfun _
at : End →∙ S
at = (λ f → f (pt S)) , refl
module L = π'LES at

private
  open IsGroupHom
  target = (Ω^ 2) S
  fibre : L.fib ≡ target
  fibre = ua∙ {A = L.fib} {B = (typ target , fst e (pt L.fib))} e refl
    ∙ sym (isHomogeneousPath _ refl (fst e (pt L.fib)))
    where
    e : typ L.fib ≃ typ target
    e = isoToEquiv (IsoSphereMapΩ {A = S} 2)

  chart : π'Gr 1 L.fib ≡ π'Gr 3 S
  chart = cong (π'Gr 1) fibre
    ∙ fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr 1 target))
    ∙ fst (GroupPath _ _) (GroupIso→GroupEquiv (GrIso-πΩ-π {A = Ω S} 1))
    ∙ fst (GroupPath _ _) (GroupIso→GroupEquiv (GrIso-πΩ-π {A = S} 2))
    ∙ sym (fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr 3 S)))

  H = ST.∣ HopfMap ∣₂
  abstract
    pair : Σ[ z ∈ ℤ ] W.square ≡ (z ℤ[ W.G ]· H)
    pair = π₂S³-gen-by-HopfMap W.square
  k = fst pair
  factor = snd pair
  k-zero : k ℤ[ W.GΣ ]· ST.∣ η₃ ∣₂ ≡ 1π' 4
  k-zero = sym (homPresℤ· W.E H k) ∙ cong (fst W.E) (sym factor) ∙ W.square-suspends-to-zero

  Kills : Group₀ → Type₀
  Kills A = (x : fst A) → k ℤ[ A ]· x ≡ GroupStr.1g (snd A)

  kills₃ : Kills W.GΣ
  kills₃ x = cases (classify₄₃ x)
    where
    cases : (x ≡ 1π' 4) ⊎ (x ≡ ST.∣ η₃ ∣₂) → k ℤ[ W.GΣ ]· x ≡ 1π' 4
    cases (inl p) = cong (k ℤ[ W.GΣ ]·_) p ∙ rUnitℤ· W.GΣ k
    cases (inr p) = cong (k ℤ[ W.GΣ ]·_) p ∙ k-zero

  post = π'∘∙Hom 3 HopfMap
  over : (x : π' 4 (S₊∙ 3)) → k ℤ[ π'Gr 3 S ]· fst post x ≡ 1π' 4
  over x = sym (homPresℤ· post x k) ∙ cong (fst post) (kills₃ x) ∙ pres1 (snd post)

  form : (f : S₊∙ 4 →∙ S) (u : S₊∙ 4 →∙ S₊∙ 3) → HopfMap ∘∙ u ≡ f →
    k ℤ[ π'Gr 3 S ]· ST.∣ f ∣₂ ≡ 1π' 4
  form f u p = cong (k ℤ[ π'Gr 3 S ]·_) (cong ST.∣_∣₂ (sym p)) ∙ over ST.∣ u ∣₂

  kills₂ : Kills (π'Gr 3 S)
  kills₂ = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    form f (fst (lift-four-through-Hopf f)) (snd (lift-four-through-Hopf f))

  zero : isInKer (L.B→fib 1) W.square
  zero = cong (fst (L.B→fib 1)) factor ∙ homPresℤ· (L.B→fib 1) H k
    ∙ subst Kills (sym chart) kills₂ (fst (L.B→fib 1) H)

Action : Type₀
Action = Σ[ f ∈ S₊∙ 3 →∙ End ] at ∘∙ f ≡ W.w

exists : PT.∥ Action ∥₁
exists = PT.rec PT.squash₁ (λ { (u , p) → choose u p })
  (L.Ker-B→fib⊂Im-A→B 1 W.square zero)
  where
  choose : (u : π' 3 End) → fst (L.A→B 2) u ≡ W.square → PT.∥ Action ∥₁
  choose = ST.elim (λ _ → isProp→isSet (λ f g → funExt λ p → PT.squash₁ (f p) (g p)))
    λ f p → PT.map (f ,_) (Iso.fun ST.PathIdTrunc₀Iso p)

pointwise : (a : Action) (z : S₊ 3) → isEquiv (fst (fst a) z)
pointwise a = sphereElim 2 (λ z → isProp→isOfHLevelSuc 2 (isPropIsEquiv _))
  (subst isEquiv (sym (snd (fst a))) (snd (idEquiv _)))
