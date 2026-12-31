{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EightLetterGap where

-- The apparent correction to π₂₄ is zero. In M(ℤ/3,22)
-- both adjacent stable sphere groups have exponent two, so
-- multiplication by three is invertible on both of them.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (inverse)
open import RelativeMultiple using (Killed)
open import EightLetterComparison using (James; Agreement)
import EightLetterFibre
import EighthCorrection
import EighthGapTwentyFour
import CyclicMooreComparison as Moore
import CyclicMooreBound
import MooreCyclic

private
  module A = MooreCyclic.Model 20 3 using (module At; module U; g)
  module V = A.At 21 (19 , refl) (18 , refl) (19 , refl) (18 , refl) using (F; G; b; cover; kill)

module Given (first : Killed 2 (π'Gr 22 (S₊∙ 22))) (second : Killed 2 (π'Gr 23 (S₊∙ 22))) where
  private
    abstract
      trivial : (x : fst V.G) → x ≡ 1π' _
      trivial x = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst V.b) (sym (snd (inverse 2 3 1 1 refl) V.F v (second v)))
        ∙ cong (fst V.b) (GroupStr.·IdR (snd V.F) _)
        ∙ V.kill v }) (V.cover 2 (inverse 3 2 2 1 refl) first x)

      small : Killed 1 (π'Gr 23 Moore.M)
      small x = T.rec (S.squash₂ _ _) (λ e →
        subst (λ u → Killed 1 (π'Gr 23 (P.cofib∙ (fst u)))) e
          (λ v → GroupStr.·IdR (snd V.G) v ∙ trivial v) x)
        (Iso.fun (S.PathIdTrunc₀Iso {a = A.g} {b = Moore.P.degree})
          (A.U.suspended ∙ sym Moore.P.mark))

  module On (h : James) (p : Agreement h) where
    open EightLetterFibre.On h p using (module F; module G; j)
    module K = EighthCorrection.On h p
    module C = EighthGapTwentyFour.Over (fst h) (pt F.fib) (fst j) K.stage-map K.target-connectivity
      using (vanish)

    abstract
      gap : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G.fib) ∥₁ → isContr (π' 24 G.fib)
      gap chart = 1π' _ , λ x → sym (CyclicMooreBound.At.bound 1 small G.fib
        K.stage-connectivity chart (K.gap chart) C.vanish x) ∙ GroupStr.·IdR (snd (π'Gr 23 G.fib)) x
