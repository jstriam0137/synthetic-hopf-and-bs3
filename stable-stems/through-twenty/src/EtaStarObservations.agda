{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarObservations where

-- The first Adams layer at S⁴⁶ observes 46,47,49,53,61,77.
-- The extension obstruction on the Moore space therefore forces the
-- 61-coordinate, while all maps in degrees 62 through 76 lift.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (<→≢; _<_; <-trans; <-+ˡ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiniteEMLifting as LiftEM
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
open import AdamsStage using (Spots; module State)
open import FreeSteenrodLayer using (module Layer)
open import StableProfiles using (P1)
open import SteenrodChains using (shift)
open import AdamsDoubleReadout using (module Component)
import EtaStarCone
import EtaStarCoordinates
open ST using (∣_∣₂)

private module L = Layer P1 44
private
  mark : L.Idx
  mark = 4 , tt

  only : (i : L.Idx) → (¬ (suc (L.m i) ≡ 61)) ⊎ (i ≡ mark)
  only (0 , _) = inl (<→≢ (14 , refl))
  only (1 , _) = inl (<→≢ (13 , refl))
  only (2 , _) = inl (<→≢ (11 , refl))
  only (3 , _) = inl (<→≢ (7 , refl))
  only (4 , tt) = inr refl
  only (5 , _) = inl (λ p → <→≢ (15 , refl) (sym p))
  only (suc (suc (suc (suc (suc (suc _))))) , ())

  module Gap (m : ℕ) (bound : m < 15) where
    low : 61 < 62 + m
    low = m , +-comm m 62

    missing : (i : L.Idx) → ¬ (suc (L.m i) ≡ 62 + m)
    missing (0 , _) = <→≢ (<-trans (14 , refl) low)
    missing (1 , _) = <→≢ (<-trans (13 , refl) low)
    missing (2 , _) = <→≢ (<-trans (11 , refl) low)
    missing (3 , _) = <→≢ (<-trans (7 , refl) low)
    missing (4 , _) = <→≢ low
    missing (5 , _) = λ p → <→≢ (<-+ˡ {k = 62} bound) (sym p)
    missing (suc (suc (suc (suc (suc (suc _))))) , ())

module At {X : Pointed₀} (o : Spots P1 44 X) where
  module A = State P1 44 X o
  open A.S using (q)
  private module Lifted (m : ℕ) (f : S₊∙ (62 + m) →∙ X) = LiftEM.Coordinates {L = L.coordinates} o f

  abstract
    lift : (m : ℕ) → m < 15 → (f : S₊∙ (62 + m) →∙ X) → PT.∥ Lifted.LiftData m f ∥₁
    lift m h f = Lifted.merely-lift m f
      (λ i → Sphere.Initial.other-degree (61 + m) (L.m i) (Gap.missing m h i) ∣ o i ∘∙ f ∣₂)

  module For {m : ℕ} (u : S₊∙ 53 →∙ X) (a : S₊∙ 60 →∙ S₊∙ 53)
    (h : S₊∙ (3 + m) →∙ S₊∙ 60) where
    private
      module E = EtaStarCone.Level.At u a h using (module Character; Left; T; extension)
      module C = EtaStarCoordinates.At u a h using (on-Moore)
      module D = E.Character q using (Obstruction; detects)
      open E using (T; extension; Left)
      module Null (p : Left) = LiftEM.Coordinates {L = L.coordinates} o (extension p ∘∙ T)
      Zero : (p : Left) (i : L.Idx) → Type
      Zero p i = ∣ o i ∘∙ (extension p ∘∙ T) ∣₂ ≡ 0ₕ∙ (suc (L.m i))

      absent : (p : Left) (i : L.Idx) → ¬ (suc (L.m i) ≡ 61) → Zero p i
      absent p i away = cong ∣_∣₂ (sym (∘∙-assoc (o i) (extension p) T))
        ∙ C.on-Moore (43 + shift P1 (fst i)) away ∣ o i ∘∙ extension p ∣₂

    abstract
      nonzero : D.Obstruction → (p : Left) →
        ¬ (coHomFun∙ 61 (extension p) (coHomFun∙ 61 q (L.fundamental 4)) ≡ 0ₕ∙ 61)
      nonzero obs p zero = PT.rec Empty.isProp⊥ (D.detects obs p) (Null.merely-null p all)
        where
        here : Zero p mark
        here = cong ∣_∣₂ (sym (∘∙-assoc (o mark) (extension p) T))
          ∙ cong (coHomFun∙ 61 T)
            (cong (coHomFun∙ 61 (extension p)) (sym (Component.reads P1 44 X o mark)) ∙ zero)
          ∙ IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} 61 T))
        all : (i : L.Idx) → Zero p i
        all i with only i
        ... | inl away = absent p i away
        ... | inr e = subst (Zero p) (sym e) here
