{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthIntegralBottom where

-- Reduction to the kernel of the bottom inclusion in J₂(S⁴).
-- TwelfthFinish bounds this kernel, and TwelfthBottom applies From.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using
  (GroupEquiv; IsGroupHom; isInKer; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compGroupEquiv; GroupEquivDirProd; idGroupEquiv;
   isMono→isInjective; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import RimInjection using (b)
open import SevenFibreHopf using (module Adj)
open import UnstableClient using (quaternionic)
open import TwelfthFourthTest using (A; E)
open import TwelfthQuaternionicTest using (B; E₃)
open import TwelfthThreeAxes using (axes; mono; two)
open import TwelfthBinary using (D)
open import TwelfthFiniteJames using (read)
import BinaryExponent
import SeventhDetection as Low
import StemSeven.JamesReading as J
import TwelfthThirdTransfer
import TwelfthFiveChart
import TwelfthAtThree
open IsGroupHom

include = π'∘∙Hom 15 b
enter = compGroupHom E₃ include

private
  module M = J.M
  module U = Adj (S₊∙ 4) 15
  change = π'∘∙Hom 15 J.identity
  evaluate = M.InDegree.realize 15

  abstract
    base : (v : fst A) → fst (M.Q.A→B 15) v ≡ fst change (fst include v)
    base = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂
      (cong (_∘∙ u) (ΣPathP (refl , lUnit (snd M.bottom)))
        ∙ ∘∙-assoc J.identity b u)

    agrees : (x : fst TwelfthThirdTransfer.G) → fst evaluate (fst change x) ≡ fst U.up (fst read x)
    agrees = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong (fst U.up) (cong S.∣_∣₂ (sym (∘∙-assoc M.read J.identity u)))

    dies : (x : fst D) → isInKer read (fst enter x)
    dies x = isoFunInjective (fst U.adj) _ _
      (sym (agrees (fst enter x)) ∙ cong (fst evaluate) (sym (base (fst E₃ x)))
        ∙ M.InDegree.realize-bottom 15 (fst E₃ x) ∙ TwelfthFiveChart.double x
        ∙ sym (pres1 (snd U.up)))

abstract
  to-apex : (x : fst D) → isInKer enter x → isInKer (M.Q.A→B 15) (fst E₃ x)
  to-apex x t = base (fst E₃ x) ∙ cong (fst change) t ∙ pres1 (snd change)

  fourfold : (x : fst D) → isInKer enter (pos 4 ℤ[ D ]· x)
  fourfold x = homPresℤ· enter x (pos 4) ∙ TwelfthThirdTransfer.four _ (dies x)

-- A pointwise power of two suffices, with no global bound assumed.
Condition : Type₀
Condition = (x : fst D) → isInKer enter x →
  T.∥ Σ[ k ∈ ℕ ] Period (2 ^ k) D x ∥₁

module From (c : Condition) where
  abstract
    all : isSurjective axes
    all x = T.rec T.squash₁ (λ { (k , p) → TwelfthAtThree.cover (suc (suc k)) x
      (multiply D x 2 (2 ^ suc k) ∙ BinaryExponent.commute D 2 (2 ^ suc k) x
        ∙ multiply D (pos 2 ℤ[ D ]· x) 2 (2 ^ k)
        ∙ BinaryExponent.commute D 2 (2 ^ k) (pos 2 ℤ[ D ]· x)
        ∙ cong (pos (2 ^ k) ℤ[ D ]·_) (sym (multiply D x 2 2)) ∙ p) })
      (c _ (fourfold x))

  three : GroupEquiv Low.B D
  three = BijectionIsoToGroupEquiv (bijIso axes (isMono→isInjective axes mono) all)

  four : GroupEquiv (DirProd B Low.B) A
  four = compGroupEquiv (GroupEquivDirProd idGroupEquiv three) (quaternionic 14)

abstract
  necessary : isSurjective axes → Condition
  necessary onto x _ = T.map (λ { (y , p) → 1 , subst (Period 2 D) p (two y) }) (onto x)
