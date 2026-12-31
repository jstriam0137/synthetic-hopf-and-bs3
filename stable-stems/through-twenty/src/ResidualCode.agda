{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ResidualCode where

-- A single nonunit column is compared with the pointed mapping
-- cone of its coefficient map. Projection to either component of a
-- product commutes with the square and its specified nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Connected using (isConnected)
import BasedLoopHomotopy
import GraphTrace
import GraphProjection

module For (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X)))))))
  (K : Pointed₀) (μ : K →∙ K) where
  module A = GraphTrace.On X c
  open A using (B; R)
  module With (t : typ B → R →∙ K) (v : B →∙ Ω K)
    (link : A.At.A.W.compare K t ≡ Ω→ μ ∘∙ v) where
    module Into (Z : Pointed₀) where
      module G = A.At Z
      module P = BasedLoopHomotopy.Into Z
      D = K →∙ Z
      Point = const∙ K Z
      Q : D → Type
      Q a = a ∘∙ μ ≡ Point
      Cone = Σ D Q

      left : D → typ B → R →∙ Z
      left a b = a ∘∙ t b
      right : D → B →∙ Ω Z
      right a = Ω→ a ∘∙ v

      square : (a : D) → G.A.W.compare (left a) ≡ right (a ∘∙ μ)
      square a = P.based _ _ (funExt λ b → Ω→∘ a (t b) b
        ∙ cong (fst (Ω→ a)) (λ i → fst (link i) b)
        ∙ sym (Ω→∘ a μ (fst v b)))

      neutral : right Point ≡ const∙ _ _
      neutral = P.based _ _ (funExt λ _ → sym (rUnit _))

      from : (a : D) → Q a → G.A.W.compare (left a) ≡ const∙ _ _
      from a p = square a ∙∙ cong right p ∙∙ neutral

      code : Cone → G.C
      code (a , p) = left a , from a p

    module Product (P : Bool → Pointed₀) (b : Bool) where
      module F = GraphProjection.On X c P b
      module U = Into F.Γ using (Cone; code)
      module V = Into (P b) using (Cone; code)

      project : U.Cone → V.Cone
      fst (fst (project u)) x = fst (fst u) x b
      snd (fst (project u)) i = snd (fst u) i b
      fst (snd (project u) i) x = fst (snd u i) x b
      snd (snd (project u) i) j = snd (snd u i) j b

      natural : (u : U.Cone) → F.cone (U.code u) ≡ V.code (project u)
      natural u = refl
