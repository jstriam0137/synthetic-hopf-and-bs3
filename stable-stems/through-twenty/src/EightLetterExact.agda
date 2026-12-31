{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EightLetterExact where

-- The previous Whitehead column supplies four distinct boundary
-- values. Since the source also has four elements this forces the
-- next Hopf homomorphism to vanish, giving surjectivity of E₈.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEq; retEq)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemThree.FiniteFamilyBound using (Bound)
open import RelativeMultiple using (Killed)
open import EightLetterComparison using (James; Agreement)
open import EightLetterFibre using (X)
open import EightLetterWhitehead public using (A₈; A₉; E₈; P₈; module W; module L)
import EightLetterWhitehead
import EightLetterFibre
import EightLetterGap
import BoundaryInjection
open IsGroupHom

P = π'∘∙Hom 22 W.w
E = suspMapπ'Hom {A = X} 22
U = π'Gr 22 (S₊∙ 15)
Z = π'Gr 24 (S₊∙ 17)

module Given (first : Killed 2 (π'Gr 22 (S₊∙ 22))) (second : Killed 2 (π'Gr 23 (S₊∙ 22))) where
  module On (h : James) (p : Agreement h) where
    open EightLetterFibre.On h p using (module F; module G; j)
    module V = EightLetterWhitehead.On h p
    module K = EightLetterGap.Given.On first second h p
    module At (chart : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G.fib) ∥₁) where
      abstract
        inject : isInjective V.H.include
        inject x t = T.rec (S.squash₂ _ _) (λ { (v , q) → sym q
          ∙ cong (fst (G.fib→A 23)) (isContr→isProp (K.gap chart) _ _) ∙ pres1 (snd (G.fib→A 23)) })
          (G.Ker-A→B⊂Im-fib→A 23 x t)

        surject : isSurjective V.H.include
        surject y = G.Ker-B→fib⊂Im-A→B 22 y (isContr→isProp (K.K.gap chart) _ _)

        kernel : (x : fst A₈) → isInKer E₈ x → isInIm P₈ x
        kernel = V.kernel inject

      private
        bridge = BijectionIsoToGroupEquiv (bijIso V.H.include inject surject)
        module High = L.Degree h j (λ _ → refl) 23 (snd (fst bridge))

      module From (low : isEquiv (fst (G.A→B 22))) (axis : Fin 4 ≃ fst U)
        (small : Bound 4 (fst Z)) (mono : isInjective P)
        (kill : (x : fst U) → isInKer E (fst P x)) where
        private
          module D = L.Degree h j (λ _ → refl) 22 low
          module R = BoundaryInjection.At {n = 4} D.boundary small (λ i → fst P (fst axis i))
            (λ {i} {j} q → sym (retEq axis i)
              ∙ cong (invEq axis) (isInjective→isMono P mono {fst axis i} {fst axis j} q)
              ∙ retEq axis j)
            (λ i → D.previous _ (kill (fst axis i)))

        abstract
          onto : isSurjective E₈
          onto y = High.exact y (R.injective _ (D.following y))
