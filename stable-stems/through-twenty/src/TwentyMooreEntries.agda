{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyMooreEntries where

-- The middle and right entries for a stem-twenty Toda value on S⁹.
-- The projection of β is E⁴x. The freedom to add a bottom-cell class
-- lets us impose αβ = 0 without imposing a second condition on x.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (ΣPathP; _×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)

private module PointedLiftCorrection where
  -- Change a spherical lift along i so that it dies under g,
  -- without changing its projection under q.
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Foundations.HLevels using (isOfHLevelΠ)
  open ST using (∣_∣₂)
  open IsGroupHom

  module At (n : ℕ) {A B C D : Pointed₀}
    (i : A →∙ B) (q : B →∙ D) (g : B →∙ C) (z : A →∙ C)
    (zero : ∣ q ∘∙ i ∣₂ ≡ ∣ const∙ A D ∣₂)
    (restrict : ∣ g ∘∙ i ∣₂ ≡ ∣ z ∣₂)
    (onto : isSurjective (π'∘∙Hom n z)) where
    private
      module X = GroupStr (snd (π'Gr n B))
      module Y = GroupStr (snd (π'Gr n C))
      module Z = GroupStr (snd (π'Gr n D))
      incl = π'∘∙Hom n i
      Q = π'∘∙Hom n q
      G = π'∘∙Hom n g
      K = π'∘∙Hom n z

      abstract
        vanishes : (y : fst (π'Gr n A)) → fst Q (fst incl y) ≡ Z.1g
        vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          sym (cong ∣_∣₂ (∘∙-assoc q i u)) ∙ cong (ST.map (_∘∙ u)) zero
          ∙ cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

        factors : (y : fst (π'Gr n A)) → fst G (fst incl y) ≡ fst K y
        factors = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          sym (cong ∣_∣₂ (∘∙-assoc g i u)) ∙ cong (ST.map (_∘∙ u)) restrict

    Lifts : fst (π'Gr n B) → Type₀
    Lifts x = T.∥ Σ[ h ∈ (S₊∙ (suc n) →∙ B) ]
      (∣ q ∘∙ h ∣₂ ≡ fst Q x) × (∣ g ∘∙ h ∣₂ ≡ 1π' (suc n)) ∥₁

    abstract
      choose : (x : fst (π'Gr n B)) → Lifts x
      choose x = T.rec T.squash₁ (λ { (y , p) →
        take (x X.· fst incl y)
          (pres· (snd Q) x (fst incl y) ∙ cong (fst Q x Z.·_) (vanishes y) ∙ Z.·IdR _)
          (pres· (snd G) x (fst incl y) ∙ cong (fst G x Y.·_) (factors y ∙ p)
            ∙ Y.·InvR _) }) (onto (Y.inv (fst G x)))
        where
        take : (w : fst (π'Gr n B)) → fst Q w ≡ fst Q x → fst G w ≡ Y.1g → Lifts x
        take = ST.elim (λ _ → isOfHLevelΠ 2 λ _ → isOfHLevelΠ 2 λ _ →
          isProp→isSet T.squash₁) λ h a b → T.∣ h , a , b ∣₁

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout using (inl; inr; push)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (merid)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspendedEtaChain using (η₃)
open import HigherStems.ScalarComposition using (target-degree)
open import SuspendedCofiber using (module Adjunction; module On)
open import SuspendedClasses using (pointed)
open import HigherStems.SuspendedDegree using (ordinary-source-degree; ordinary-degree-class)
import LowMooreAdjoint as Single
import StemSeven.EtaPre as Pre
import MooreUnitPair as P
module Correction = PointedLiftCorrection
import Toda
open ST using (∣_∣₂)
open IsGroupHom
open Adjunction

private η = Stem.suspend 1 η₃
M = up 2 P.M
i = up∙ 2 P.bottom
q = up∙ 2 P.top
η₁₂ = η 9
A = π'Gr 23 (S₊∙ 10)
Ext = M →∙ S₊∙ 12
Lifted = S₊∙ 28 →∙ M

private
  module C = On.At P.degree 2 (S₊∙ 12)
  E₁₁ = suspMapπ'Hom {A = S₊∙ 12} 10
  E₁₂ = suspMapπ'Hom {A = S₊∙ 13} 11
  abstract
    zero : ∣ q ∘∙ i ∣₂ ≡ 1π' 13
    zero = sym (cong ∣_∣₂ (up∙-composition 2 P.top P.bottom))
      ∙ cong ∣_∣₂ (Pre.With.to-normal (Single.s (P.top ∘∙ P.bottom)))
      ∙ cong (fst E₁₂) (cong ∣_∣₂ (Pre.With.to-normal (P.top ∘∙ P.bottom))
      ∙ cong (fst E₁₁)
          (pointed (isConnectedSubtr 3 10 (sphereConnected 12))
            (P.top ∘∙ P.bottom) (const∙ _ _) (funExt λ _ → sym (merid (pt (S₊∙ 11)))))
      ∙ pres1 (snd E₁₁)) ∙ pres1 (snd E₁₂)

    extend : C.Extension η₁₂
    extend = C.extend η₁₂ (cong (fst (π'∘∙Hom 12 η₁₂))
      (cong (ST.map Single.s) (ordinary-degree-class 10 2))
      ∙ ordinary-source-degree 11 2 η₁₂
      ∙ Chart.period 1 _ (first 9) ∣ η₁₂ ∣₂)

module OnSphere (f : S₊∙ 12 →∙ S₊∙ 9)
  (low : isContr (π' 13 (S₊∙ 9))) (high : isContr (π' 14 (S₊∙ 9))) where
  abstract
    left : (α : Ext) → ∣ f ∘∙ α ∣₂ ≡ ∣ const∙ M (S₊∙ 9) ∣₂
    left α = On.unique P.degree 1 (S₊∙ 9) high (f ∘∙ α) (const∙ _ _)
      (isContr→isProp low _ _)

E₁₀ = suspMapπ'Hom {A = S₊∙ 10} 23
lift₁₁ = suspMapπ'Hom {A = S₊∙ 11} 24
lift₁₂ = suspMapπ'Hom {A = S₊∙ 12} 25
E₁₃ = suspMapπ'Hom {A = S₊∙ 13} 26
E⁴ : fst A → π' 28 (S₊∙ 14)
E⁴ = λ x → fst E₁₃ (fst lift₁₂ (fst lift₁₁ (fst E₁₀ x)))

module From (u : S₊∙ 24 →∙ S₊∙ 10) (k : pos 2 ℤ[ A ]· ∣ u ∣₂ ≡ 1π' 24) where
  private
    module B = Toda.Triple (idfun∙ (S₊∙ 11)) P.degree (suspMap 23 u)
    abstract
      right : T.∥ B.Right ∥₁
      right = Iso.fun ST.PathIdTrunc₀Iso
        (target-degree u 2 ∙ sym (homPresℤ· E₁₀ ∣ u ∣₂ (pos 2))
          ∙ cong (fst E₁₀) k ∙ pres1 (snd E₁₀))

      top : (p : B.Right) → ∣ q ∘∙ up∙ 2 (B.coextension p) ∣₂ ≡ E⁴ ∣ u ∣₂
      top p = sym (cong ∣_∣₂ (up∙-composition 2 P.top (B.coextension p)))
        ∙ cong (ST.map (up∙ 2)) (cong ∣_∣₂
          (cong (_∘∙ B.coextension p) (ΣPathP (funExt eq , refl)) ∙ B.lift p))
        ∙ cong ∣_∣₂ (Pre.With.to-normal (Single.s v))
        ∙ cong (fst E₁₃) (cong ∣_∣₂ (Pre.With.to-normal v))
        where
        v : S₊∙ 26 →∙ S₊∙ 12
        v = suspMap 24 (suspMap 23 u)
        eq : (x : typ P.M) → fst P.top x ≡ fst B.projection x
        eq (inl tt) = refl
        eq (inr _) = refl
        eq (push _ t) = refl

  abstract
    entries : isSurjective (π'∘∙Hom 27 η₁₂) →
      T.∥ Σ[ α ∈ Ext ] Σ[ β ∈ Lifted ]
        (∣ α ∘∙ i ∣₂ ≡ ∣ η₁₂ ∣₂) × (∣ q ∘∙ β ∣₂ ≡ E⁴ ∣ u ∣₂) ×
        (∣ α ∘∙ β ∣₂ ≡ 1π' 28) ∥₁
    entries onto = T.rec2 T.squash₁ (λ { (α , a) p →
      T.map (λ { (β , b , c) → α , β , a , b ∙ top p , c })
        (Correction.At.choose 27 i q α η₁₂ zero a onto ∣ up∙ 2 (B.coextension p) ∣₂)
      }) extend right
