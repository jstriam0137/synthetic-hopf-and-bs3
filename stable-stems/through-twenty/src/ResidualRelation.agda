{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ResidualRelation where

-- An explicit relation between maps out of the exceptional cone
-- and out of the fourth suspension of the double suspension fibre.
-- Keeping the cone data as witnesses avoids any naturality assumption
-- on a chosen inverse equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; compIso; invIso; isoToEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; ΩSuspAdjointIso)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnected)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (pointedConeMappingIso)
import GraphTrace
import GraphProjection
import ResidualCode
import ShearComparison

Σ₄ : Pointed₀ → Pointed₀
Σ₄ A = Susp∙ (typ (Susp∙ (typ (Susp∙ (typ (Susp∙ (typ A)))))))

adj : (F Z : Pointed₀) → Iso (Σ₄ F →∙ Z) (F →∙ Ω (Ω (Ω (Ω Z))))
adj F Z = invIso (compIso ΩSuspAdjointIso (compIso ΩSuspAdjointIso
  (compIso ΩSuspAdjointIso ΩSuspAdjointIso)))

module For (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X)))))))
  (K : Pointed₀) (μ : K →∙ K) where
  module A = GraphTrace.On X c
  open A using (B; R)
  T = cofib∙ (fst μ)
  F = A.At.H.F T
  W = Σ₄ F

  module With (t : typ B → R →∙ K) (v : B →∙ Ω K)
    (link : A.At.A.W.compare K t ≡ Ω→ μ ∘∙ v) where
    module C = ResidualCode.For.With X c K μ t v link

    module At (Z : Pointed₀) where
      module M = C.Into Z
      module G = A.At Z
      cone : M.Cone ≃ (T →∙ Z)
      cone = isoToEquiv (pointedConeMappingIso μ Z)
      free : (W →∙ Z) ≃ G.Class
      free = isoToEquiv (adj F Z)

      Test : (T →∙ Z) → (W →∙ Z) → Type
      Test a b = Σ[ u ∈ M.Cone ] (fst cone u ≡ a) × G.Witness (M.code u) (fst free b)

      abstract
        total : (a : T →∙ Z) → Σ[ b ∈ (W →∙ Z) ] Test a b
        total a = invEq free g , u , secEq cone a ,
          subst (G.Witness (M.code u)) (sym (secEq free g)) (snd p)
          where
          u : M.Cone
          u = invEq cone a
          p : Σ G.Class (G.Witness (M.code u))
          p = G.realizes (M.code u)
          g : G.Class
          g = fst p

    Test = At.Test

    module Product (P : Bool → Pointed₀) where
      private module I = C.Product P true using (module F)
      module D = At I.F.Γ
      family : (Z : Pointed₀) → (a : (i : Bool) → Z →∙ P i) → Z →∙ I.F.Γ
      fst (family Z a) x i = fst (a i) x
      snd (family Z a) j i = snd (a i) j
      point : (Z : Pointed₀) → (Z →∙ I.F.Γ) → (i : Bool) → Z →∙ P i
      fst (point Z a i) x = fst a x i
      snd (point Z a i) j = snd a j i

      abstract
        observe : (a : T →∙ I.F.Γ) (b : W →∙ I.F.Γ) → D.Test a b →
          (i : Bool) → Test (P i) (point T a i) (point W b i)
        observe a b (u , e , h) i = N.project u ,
          ΣPathP (funExt eq , refl) ∙ cong (λ z → point T z i) e ,
          N.F.natural (D.M.code u) (fst D.free b) h
          where
          module N = C.Product P i
          module Z = At (P i)
          eq : (x : typ T) → fst (fst Z.cone (N.project u)) x ≡ fst (fst D.cone u) x i
          eq (inl tt) = refl
          eq (inr _) = refl
          eq (push _ _) = refl

        collect : (a : T →∙ I.F.Γ) (b : W →∙ I.F.Γ) →
          ((i : Bool) → Test (P i) (point T a i) (point W b i)) → D.Test a b
        collect a b w = u , link' ,
          GraphProjection.Together.natural X c P (D.M.code u) (fst D.free b)
            (λ i → snd (snd (w i)))
          where
          u : D.M.Cone
          fst (fst u) x i = fst (fst (fst (w i))) x
          snd (fst u) j i = snd (fst (fst (w i))) j
          fst (snd u k) x i = fst (snd (fst (w i)) k) x
          snd (snd u k) j i = snd (snd (fst (w i)) k) j
          eq : (x : typ T) (i : Bool) → fst (fst D.cone u) x i ≡
            fst (fst (At.cone (P i)) (fst (w i))) x
          eq (inl tt) i = refl
          eq (inr _) i = refl
          eq (push _ _) i = refl
          link' : fst D.cone u ≡ a
          link' = ΣPathP (funExt (λ x → funExt (eq x)) , refl)
            ∙ cong (family T) (funExt λ i → fst (snd (w i)))
