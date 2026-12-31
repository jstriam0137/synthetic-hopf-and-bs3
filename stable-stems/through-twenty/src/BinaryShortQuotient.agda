{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryShortQuotient where

-- Suppose the source of a boundary is (A × C₂) × O, with O free of
-- 2-torsion. If the short axis dies then the whole binary image is
-- covered by A, even when the target has no known finite chart.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemSeven.TorsionTransfer using (Comm)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import ChosenCharts using (C; _⊕_)
open import PrimaryVanishing using (Free)
import PrimaryVanishing
import BinaryReach
open IsGroupHom

module At {A O Y W : Group₀} (c : Comm Y) (e : GroupEquiv ((A ⊕ C 2) ⊕ O) Y)
  (d : GroupHom Y W) (free : Free 2 O)
  (off : isInKer d (fst (fst e) ((GroupStr.1g (snd A) , fone) , GroupStr.1g (snd O)))) where
  private
    module X = GroupStr (snd A)
    module V = GroupStr (snd (C 2))
    module Z = GroupStr (snd O)
    module U = GroupStr (snd W)
    f = compGroupHom (GroupEquiv→GroupHom e) d
    z : GroupHom ((A ⊕ C 2) ⊕ O) O
    z = snd , makeIsGroupHom (λ _ _ → refl)
    odd = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) z

  line : fst A → fst W
  line a = fst f ((a , fzero) , Z.1g)

  private
    abstract
      short : (b : fst (C 2)) → isInKer f ((X.1g , b) , Z.1g)
      short = ℤ/2-elim {A = λ b → isInKer f ((X.1g , b) , Z.1g)} (pres1 (snd f)) off

      read : (a : fst A) (b : fst (C 2)) (v : fst O) → v ≡ Z.1g →
        line a ≡ fst f ((a , b) , v)
      read a b v t = sym (U.·IdR _) ∙ cong (line a U.·_) (sym (short b))
        ∙ sym (pres· (snd f) ((a , fzero) , Z.1g) ((X.1g , b) , Z.1g))
        ∙ cong (fst f) (≡-× (≡-× (X.·IdR a) (V.·IdL b)) (Z.·IdL _ ∙ sym t))

      dyadic : (x : fst Y) (k : ℕ) → Period (2 ^ k) Y x →
        line (fst (fst (invEq (fst e) x))) ≡ fst d x
      dyadic x k t = read _ _ (fst odd x)
        (PrimaryVanishing.At.powers 2 free k _ (send {n = 2 ^ k} odd x t))
        ∙ cong (fst d) (secEq (fst e) x)

  abstract
    cover : T.∥ Σ[ m ∈ ℕ ] Killed (suc m) Y ∥₁ →
      (r : ℕ) (u : fst W) → Period (2 ^ r) W u → isInIm d u →
      T.∥ Σ[ a ∈ fst A ] line a ≡ u ∥₁
    cover finite r u t hit = T.map (λ { (v , p , k , q) →
      fst (fst (invEq (fst e) v)) , dyadic v k q ∙ p })
      (BinaryReach.lift c d r u t hit finite)
