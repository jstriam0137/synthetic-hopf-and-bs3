{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterPassage where

-- For S⁸ the extra cubic class in degree 22 corrects the
-- previous column but the comparison in degree 23 is an
-- equivalence. Retain the correction in the previous column
-- so the exact sequence works integrally.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import FourteenthSixDescent using (A₇; E₆)
open import FourteenFifthBounds using (nine)
open import EightLetterComparison public using (James; Agreement; extension)
open import EightLetterKernel using (P)
import EightLetterFibre
import SevenThirdWitness as W
import SevenThirdChart
import EightLetterFibre
import EightLetterKernel
import EightLetterGenerator
import CubicSeparation
import FourteenOctonionKernel as O
import EighthSuspension as V
open IsGroupHom

module A = SevenThirdChart.At nine
module Over (h : James) (p : Agreement h) where
  open EightLetterFibre.On h p using (module F; module G; j; include)
  module Low = EightLetterKernel.On h p
  private module M = EightLetterGenerator.On h p
  correction = G.fib→A 21
  high = G.A→B 22
  Witness = Σ[ z ∈ fst V.A ] (¬ isInIm P z) × isInIm (compGroupHom P include) (fst include z)

  private
    module At (x : fst A₇) (t : ¬ isInIm E₆ (pos 64 ℤ[ A₇ ]· x)) where
      module N = A.From x t
      z = fst O.E₇ N.a

      abstract
        outside : ¬ isInIm P z
        outside = T.rec Empty.isProp⊥ (λ { (w , q) → N.nz (O.injective _ (sym q
          ∙ O.only w (cong (fst O.project) q ∙ O.forget _))) })

      point : Witness
      point = z , outside , Low.preimage z (A.killed N.a (A.period x))

  abstract
    exists : T.∥ Witness ∥₁
    exists = T.map (λ { (x , t) → At.point x t }) W.witness

  module AtPoint (w : Witness) where
    private module D = V.On h p P (fst w) (fst (snd w)) (snd (snd w))
    private
      module Split = CubicSeparation.At correction P include (G.Ker-A→B⊂Im-fib→A 21)
        (fst w) (fst (snd w)) (snd (snd w))
    abstract
      preserve : (x : fst V.U) → isInKer include (fst P x) → isInKer P x
      preserve x t = T.rec (ST.squash₂ _ _) (λ { (a , s) → Split.By.preserve (M.L.powers a) s x t }) M.generates

      inj : isInjective high
      inj x t = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
        ∙ cong (fst (G.fib→A 22)) (isContr→isProp D.gap _ _) ∙ pres1 (snd (G.fib→A 22)) })
        (G.Ker-A→B⊂Im-fib→A 22 x t)

      onto : isSurjective high
      onto y = G.Ker-B→fib⊂Im-A→B 21 y (D.inject _ (G.Im-B→fib⊂Ker-fib→A 21 _ T.∣ y , refl ∣₁))

  abstract
    preserve : (x : fst V.U) → isInKer include (fst P x) → isInKer P x
    preserve x t = T.rec (ST.squash₂ _ _) (λ w → AtPoint.preserve w x t) exists

    inj : isInjective high
    inj x t = T.rec (ST.squash₂ _ _) (λ w → AtPoint.inj w x t) exists

    onto : isSurjective high
    onto y = T.rec T.squash₁ (λ w → AtPoint.onto w y) exists

  bridge = BijectionIsoToGroupEquiv (bijIso high inj onto)
