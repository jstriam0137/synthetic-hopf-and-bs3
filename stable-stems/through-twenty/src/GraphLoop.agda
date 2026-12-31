{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module GraphLoop where

-- Precomposition along the pointed word graph commutes with looping.
-- Moving the basepoint in its fibre through the equivalence suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import ColumnShift using (Connected; move)
open import HigherColumn using (shift)
import ResidualColumn

module At (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X))))))) where
  module A = ResidualColumn.For X c
  module P = A.PullGraph
  open P using (M; N; F)
  C = A.A.At.C
  t : (Z : Pointed₀) → M →∙ Z
  t = const∙ M
  G : Pointed₀ → Type₀
  G Z = fiber (F Z) (F Z (t Z))
  z : (Z : Pointed₀) → G Z
  z Z = t Z , refl

  private
    module Row (Z : Pointed₀) where
      module D = A.At Z using (module G; module P; module W; X₀; zero)
      E = cong {x = t Z} {y = t Z} (F Z)
      abstract
        value : fst D.G.out (const∙ _ _) ≡ F Z (t Z)
        value = cong (fst D.G.out)
          (sym (→∙Homogeneous≡ {f∙ = D.W.compare D.X₀} (isHomogeneousPath _ _)
            (funExt λ _ → sym (rUnit _))))
          ∙ sym (D.G.square D.X₀) ∙ cong (F Z) D.zero

        compare : C Z ≃ G Z
        compare = compEquiv (shift D.W.compare (F Z) (_ , D.P.packing) D.G.out D.G.square _)
          (pathToEquiv (cong (fiber (F Z)) value))

      paths : Iso (z Z ≡ z Z) (fiber E refl)
      Iso.fun paths p = cong fst p , λ i j → snd (p j) i
      Iso.inv paths u i = fst u i , λ j → snd u j i
      Iso.sec paths _ = refl
      Iso.ret paths _ = refl

  base : (Z : Pointed₀) → C Z
  base Z = invEq (Row.compare Z) (z Z)

  abstract
    loops : (Z : Pointed₀) → (base Z ≡ base Z) ≃ C (Ω Z)
    loops Z = compEquiv (invEquiv (congEquiv {x = z Z} {y = z Z} (invEquiv (Row.compare Z))))
      (compEquiv (isoToEquiv (Row.paths Z)) (compEquiv
        (shift (Row.E Z) (F (Ω Z)) (P.L M Z) (P.L N Z) (λ _ → refl) refl)
        (invEquiv (Row.compare (Ω Z)))))

    height : (Z : Pointed₀) → Connected (C Z) → isOfHLevel 4 (C (Ω Z)) → isOfHLevel 5 (C Z)
    height Z a h = isOfHLevelΩ→isOfHLevel 3 (move a (base Z)
      (λ p → isOfHLevel 4 (p ≡ p)) (λ _ → isPropIsOfHLevel 4)
      (isOfHLevelRespectEquiv 4 (invEquiv (loops Z)) h))
