{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighthTernaryComparison where

-- The exceptional column in degree 24 leaves a Moore correction.
-- It is only 2-primary here, so both comparison squares lift by three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupEquiv; invGroupIso)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (along)
open import MultipleLift using (Divides; module By)
open import PrimaryHeight using (cancel)
open import StemSeven.TorsionTransfer using (inverse)
open import EightLetterComparison using (James; Agreement)
open import EightLetterFibre using (X)
import EightLetterFibre
import EighthCorrection
import EighthGapTwentyFour
import CyclicMooreComparison as Moore
import CyclicMooreBound
import LoopHopf

next = suspMapπ'Hom {A = X} 23
module On (h : James) (p : Agreement h) where
  open EightLetterFibre.On h p using (module F; module G; j)
  module L = LoopHopf.Between X (S₊∙ 16)
  module H = L.With h j (λ _ → refl) 23
  module K = EighthCorrection.On h p
  module V = EighthGapTwentyFour.Over (fst h) (pt F.fib) (fst j) K.stage-map K.target-connectivity

  module At (four : Killed 4 (π'Gr 23 Moore.M))
    (chart : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G.fib) ∥₁)
    (low : Killed 2 (π'Gr 24 (S₊∙ 17))) (high : Killed 2 (π'Gr 25 (S₊∙ 17))) where
    private
      module R = By 3
      module C = CyclicMooreBound.On four G.fib K.stage-connectivity chart (K.gap chart) V.vanish
      D = π'Gr 23 G.fib
      A = π'Gr 24 (Ω (S₊∙ 17))
      B = π'Gr 23 (Ω (S₊∙ 17))

      module I = R.Exact (G.fib→A 23) (G.A→B 23) (G.B→fib 22)
        (G.Ker-A→B⊂Im-fib→A 23) (G.Im-fib→A⊂Ker-A→B 23)
        (G.Ker-B→fib⊂Im-A→B 22) (G.Im-A→B⊂Ker-B→fib 22)
        (π'-comm 22 {A = X})
      module J = R.Exact (F.B→fib 23) (F.fib→A 23) (F.A→B 23)
        (F.Ker-fib→A⊂Im-B→fib 23) (F.Im-B→fib⊂Ker-fib→A 23)
        (F.Ker-A→B⊂Im-fib→A 23) (F.Im-fib→A⊂Ker-A→B 23)
        (π'-comm 22 {A = F.fib})

      abstract
        first : Divides 3 H.include
        first = I.square (λ x → T.∣ pos 3 ℤ[ D ]· x , snd (inverse 4 3 3 2 refl) D x (C.bound x) ∣₁)
          (λ _ _ → isContr→isProp (K.gap chart) _ _)

        second : Divides 3 H.project
        second = J.square (λ x → T.∣ pos 3 ℤ[ A ]· x , snd (inverse 2 3 3 4 refl) A x
          (along 2 (GroupIso→GroupEquiv (invGroupIso (L.Target.adj 24))) high x) ∣₁)
          (λ x t → cancel {B} 3 2 (inverse 3 2 2 1 refl) x t
            (along 2 (GroupIso→GroupEquiv (invGroupIso (L.Target.adj 23))) low x))

    abstract
      square : Divides 3 next
      square = R.identify (compGroupHom H.include
        (compGroupHom H.project (L.Source.up 23))) next (λ x → sym (H.square x))
        (R.compose H.include (compGroupHom H.project (L.Source.up 23)) first
          (R.compose H.project (L.Source.up 23) second
            (R.equivalence (GroupIso→GroupEquiv (L.Source.adj 23)))))
