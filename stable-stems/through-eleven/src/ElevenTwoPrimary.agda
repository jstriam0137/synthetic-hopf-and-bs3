{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenTwoPrimary where

private
  module ElevenBinaryChart where
    -- The marked chart is indexed by a bracket member. Eliminate
    -- that choice only into propositions, in particular the uniform
    -- exponent bound and the mere existence of a cyclic chart.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Nat using (ℕ; _^_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import StemSeven.TorsionBridge using (module Along)
    open import ElevenTwoBound using (Upper; module Detected)
    open import ElevenStability using (Stable)
    open import ElevenOrderEight using (nonzero)
    open import ThreeByThree using (send; Period)
    open import EleventhCoset using (twice-bracket; computes)
    open import MuProduct using (μη²)
    import ElevenReversal as R
    import EleventhStemCandidate as E

    module From (bound : Upper) where
      private
        module C (d : E.Candidate) = Detected.Complete nonzero d bound
        abstract
          exponent : (k : ℕ) (x : fst Stable) → Period (2 ^ k) Stable x → Period 8 Stable x
          exponent k x r = T.rec (GroupStr.is-set (snd Stable) _ _) (λ d → C.reduce d k x r) E.exists

      module At {Y : Group₀} (e : GroupEquiv Stable Y) where
        private
          module B = Along Stable Y (π'-comm 22 {A = S₊∙ 13}) e
          up = GroupEquiv→GroupHom e
          down = GroupEquiv→GroupHom (invGroupEquiv e)

        module Eight = B.Stable 8

        marked : E.Candidate → GroupEquiv (ℤGroup/ 8) Eight.group
        marked d = compGroupEquiv (C.chart d) (B.At.equivalence 8)

        cyclic : T.∥ GroupEquiv (ℤGroup/ 8) Eight.group ∥₁
        cyclic = T.map marked E.exists

        abstract
          one : (d : E.Candidate) → fst (fst (fst (marked d)) (1 , tt)) ≡ fst up (fst d)
          one d = cong (fst up) (C.mark d)

          two : (d : E.Candidate) → fst (fst (fst (marked d)) (2 , tt)) ≡ fst up twice-bracket
          two d = cong (fst up) (sym (computes d))

          four : (d : E.Candidate) → fst (fst (fst (marked d)) (4 , tt)) ≡ fst up μη²
          four d = cong (fst up) (R.identity d)

          reduce : (k : ℕ) (y : fst Y) → Period (2 ^ k) Y y → Period 8 Y y
          reduce k y p = subst (Period 8 Y) (secEq (fst e) y)
            (send {n = 8} up _ (exponent k (invEq (fst e) y) (send {n = 2 ^ k} down y p)))

private
  module FiveCover where
    -- A lift of a stable class of period 16 has period 64. On those
    -- stable classes the odd rescaling used in the count is injective.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀)
    open import Cubical.Algebra.Group.Morphisms using (isInIm)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.TorsionTransfer using (inverse)
    open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ThreeByThree using (Period)
    open import BinaryExponent using (times)
    open import EleventhDescent using (A)
    open import ElevenAtTwo using (Stable; stabilize; onto; kernel-four)
    open import ElevenTwoBound using (module Large; Upper)
    open import StableEtaBound using (module High)
    open import StableFourKernel using (read; module Five)

    private
      abstract
        undo : (G : Group₀) (x : fst G) → Period 16 G x →
          pos 9 ℤ[ G ]· (pos 13 ℤ[ G ]· (pos 21 ℤ[ G ]· (pos 9 ℤ[ G ]· x))) ≡ x
        undo G x r = cong (pos 9 ℤ[ G ]·_)
          (snd (inverse 16 21 13 17 refl) G _ (times G 9 16 x r))
          ∙ snd (inverse 16 9 9 5 refl) G x r

        lift : (x : fst A) (y : fst Stable) → Period 16 Stable y → fst stabilize x ≡ y →
          Period 64 A x
        lift x y r t = multiply A x 4 16 ∙ kernel-four _ (homPresℤ· stabilize x (pos 16)
          ∙ cong (pos 16 ℤ[ Stable ]·_) t ∙ r)

      observe : fst Large.group → fst Stable
      observe y = fst High.clean (fst y)

      abstract
        cover : (y : fst Large.group) → isInIm read (observe y)
        cover (y , r) = T.map (λ { (x , t) → (x , lift x y r t) , cong (fst High.clean) t }) (onto y)

        recover : (x y : fst Large.group) → observe x ≡ observe y → x ≡ y
        recover (x , r) (y , s) t = kerGroup≡ Large.scale (sym (undo Stable x r)
          ∙ cong (pos 9 ℤ[ Stable ]·_) (cong (pos 13 ℤ[ Stable ]·_) t) ∙ undo Stable y s)

    abstract
      upper : ImageBound 8 (fst read) → Upper
      upper b l f = T.map (λ { (a , p) → a , λ i j t → recover (f i) (f j) (p i j t) })
        (image-via {m = 8} observe (fst read) cover b l f)

-- The full 2-primary subgroup in the eleventh stable stem.
-- The fourfold multiple is μη², independent of all choices.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound)
open import StemThree.GroupImageBound using (extension)
open import StableStems.Range using (module Stem)
open import StableFourKernel using (read; module On)
open import ElevenTwoBound using (Upper)
open import ElevenOrderEight public using (nonzero; kernel; involutions; separate)
open import EleventhStemCandidate public using (Candidate; exists; eight)
open import ElevenReversal public using (identity; canonical)
open import EleventhCoset public using (twice-bracket; computes)
open import MuProduct public using (μη²)
import SpectrumCharts as Sections
import ElevenOrderEight
import SixthSquare
import SixthVanish
import FiveJames
import FourthBinary

module Detection where
  open ElevenOrderEight public
module Comparison where
  open SixthSquare public
module Vanishing where
  open SixthVanish public

abstract
  count : ImageBound 8 (fst read)
  count = T.rec (isPropImageBound 8 (fst read))
    (λ { (h , p) → extension read (On.H h p) {m = 2} {n = 4}
      (FourthBinary.On.bound h p) (On.bound h p) }) FiveJames.extension

  upper : Upper
  upper = FiveCover.upper count

module Chart = ElevenBinaryChart.From upper
module Stable (k : ℕ) = Chart.At (Stem.stabilize 11 k)
module Spectrum (k : ℕ) = Chart.At (Sections.from-base 11 k)
