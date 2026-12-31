{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyRimTransfer where

-- The binary Hopf column on S¹⁴ contains 30σ through 210σ as well
-- as zero. On the other side the Whitehead kernel on S¹⁴ is covered
-- by the order-sixteen line on 15σ.

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (compEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; _+_; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Relation.Nullary using (Discrete)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (Comm; two)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (source-bound; Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import BoundedSuspension using (Bounded)
open import BinaryFlagChart using (Plane)
open import BinaryAscent using (Lower; through)
open import BinaryBounds using (Upper; Image)
open import BinaryDescent using (module Step)
open import KernelLabels using (Reach)
open import ThreeByThree using (send; Period)
import BinaryKernelBound
import BinaryReach
import CyclicKernelMultiple
import CyclicPrimaryLine as Line
import FiniteKernelComparison
import JamesInvariant
import JamesGap

A : ℕ → Group₀
A n = π'Gr (19 + n) (S₊∙ n)
c : (n : ℕ) → Comm (A n)
c n = π'-comm (18 + n) {A = S₊∙ n}
module Thirteen = JamesInvariant.James 11 30 (4 , refl) (3 , refl)
module X = JamesGap.At 11 30
module Y = JamesGap.At 12 31
E₁₃ = Thirteen.E
H₁₄ = Thirteen.H
E₁₄ = Y.E
P₁₃ = X.Current.attaching
P₁₄ = Y.Current.attaching
module R₁₄ = Step (c 14) (c 15) E₁₄
module R₁₃ = Step (c 13) (c 14) E₁₃ using (extend; factor)
module K₁₄ = BinaryKernelBound.At (c 14) E₁₄
module K₁₃ = BinaryKernelBound.At (c 13) E₁₃ using (BoundAt; bound)

L = π'Gr 31 (S₊∙ 13)

module At
  (seventh : (k : ℕ) → GroupEquiv (ℤGroup/ 240) (Stem.G 7 k))
  (eighth : GroupEquiv Plane (Stem.G 8 15))
  (period : Period 2 L (fst Thirteen.P (Chart.generator 239 (Stem.G 7 16) (seventh 16))))
  (finite : Bounded (A 13))
  (test : Discrete (fst (A 13))) where

  module Hopf = Line.With 6 29 239 (seventh 16) refl
  module Seventh = Line.With 14 14 239 (seventh 18) refl
  module Binary = Seventh.At (two 7) using (binary)
  axis = compGroupHom Seventh.line P₁₄
  private
    module V = Chart 239 (Stem.G 7 16) (seventh 16) using (generator; period)
    keys = compEquiv (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {2}))) (fst eighth)
    module Compare = FiniteKernelComparison.Along P₁₃ E₁₃ X.Current.killed
      (X.Current.preimage (4 , refl) (3 , refl)) 4 keys test using (compare)

    abstract
      vanishes : isInKer Thirteen.P Hopf.g
      vanishes = homPresℤ· Thirteen.P V.generator (pos 30)
        ∙ multiply L (fst Thirteen.P V.generator) 15 2
        ∙ cong (pos 15 ℤ[ L ]·_) period ∙ rUnitℤ· L (pos 15)

  abstract
    lift : (i : Fin 8) → isInIm H₁₄ (fst Hopf.line i)
    lift i = Thirteen.exact-P _ (homPresℤ· Thirteen.P Hopf.g (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ L ]·_) vanishes ∙ rUnitℤ· L (pos (fst i)))

    bounded₁₄ : Bounded (A 14)
    bounded₁₄ = T.map (λ { (n , h) → _ ,
      CyclicKernelMultiple.extension E₁₃ H₁₄ Thirteen.exact (suc n) 240 h V.period }) finite

    hopf : (i : Fin 8) → Reach H₁₄ (fst Hopf.line i)
    hopf i = BinaryReach.lift (c 14) H₁₄ 3 _ (Hopf.member i) (lift i) bounded₁₄

    cover : (r : ℕ) (x : fst (A 14)) → Period (2 ^ r) (A 14) x →
      isInKer E₁₄ x → isInIm axis x
    cover r x t z = Binary.binary (π'-comm 32 {A = S₊∙ 27}) P₁₄ r _ t
      (Y.Current.preimage (6 , refl) (5 , refl) x z)

    small : Bound 4 (fst (Stem.G 8 15))
    small = equivalence-bound keys (fin-bound 4)

    kernel₁₃ : K₁₃.BoundAt 4
    kernel₁₃ = K₁₃.bound 4 (fst P₁₃) (λ _ x _ → X.Current.preimage (4 , refl) (3 , refl) x)
      (source-bound (fst P₁₃) small)

    kernel₁₄ : K₁₄.BoundAt 16
    kernel₁₄ = K₁₄.bound 16 (fst axis) cover (source-bound (fst axis) (fin-bound 16))

    fourteen : Upper {A 15} 8 (c 15) → Upper {A 14} 128 (c 14)
    fourteen b = R₁₄.extend 8 16 (fst axis) (R₁₄.via 8 b) cover (source-bound (fst axis) (fin-bound 16))

    image₁₃ : Upper {A 14} 128 (c 14) → Image 16 (c 13) E₁₃
    image₁₃ b = R₁₃.factor H₁₄ Thirteen.suspends 7 16 b Hopf.family hopf

    thirteen : Upper {A 14} 128 (c 14) → Upper {A 13} 64 (c 13)
    thirteen b = R₁₃.extend 16 4 (fst P₁₃) (image₁₃ b)
      (λ _ x _ → X.Current.preimage (4 , refl) (3 , refl) x) (source-bound (fst P₁₃) small)

    fourteen-low : Lower {A 13} 64 (c 13) → Lower {A 14} 128 (c 14)
    fourteen-low b = through (c 13) (c 14) E₁₃ H₁₄ Thirteen.suspends 4 16 8 kernel₁₃
      (λ _ x y → Compare.compare (fst x) (fst y)) b Hopf.family hopf
