{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenEtaKernel where

-- Among binary involutions in stem 18, the kernel of right
-- multiplication by η has just one nonzero element.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Morphisms
open import ThreeByThree using (send; Period)

private module DetectedInvolution where
  -- A map reading the C₂ coordinate of C₂ₘ × C₂ leaves just
  -- one possible nonzero involution in its kernel.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
  open import Cubical.Data.Fin.Base using (Fin; fone)
  open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  import CyclicInvolutionLine
  import CyclicAxes
  open IsGroupHom

  module At (n m : ℕ) (size : 2 · m ≡ suc (suc n)) {G : Group₀}
    (e : GroupEquiv (DirProd (ℤGroup/ suc (suc n)) (ℤGroup/ 2)) G) where
    module A = GroupStr (snd G)
    module B = CyclicAxes.With n 0 e using (j; left)
    private
      X = ℤGroup/ suc (suc n)
      Y = ℤGroup/ 2
      module V = GroupStr (snd Y)
      module Z = CyclicInvolutionLine.At {X} +ₘ-comm (suc n) m idGroupEquiv size using (cases)
      p : GroupHom G X
      p = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e))
        (fst , makeIsGroupHom (λ _ _ → refl))
      i : GroupHom X G
      i = compGroupHom ((λ u → u , V.1g) , makeIsGroupHom
        (λ u v j → GroupStr._·_ (snd X) u v , sym (V.·IdR V.1g) j)) (GroupEquiv→GroupHom e)

    module Test {H : Group₀} (y : fst H) (live : ¬ (y ≡ GroupStr.1g (snd H))) where
      module R = GroupStr (snd H)
      Read = λ (j : Fin 2) → pos (fst j) ℤ[ H ]· y ≡ R.1g
      private
        abstract
          check : (j : Fin 2) → Read j → j ≡ V.1g
          check = ℤ/2-elim {A = λ j → Read j → j ≡ V.1g}
            (λ _ → refl) (λ t → Empty.rec (live (sym (R.·IdR y) ∙ t)))

          recover : (x : fst G) → pos (B.j x) ℤ[ H ]· y ≡ R.1g → x ≡ fst i (fst p x)
          recover x q = sym (secEq (fst e) x)
            ∙ cong (λ j → fst (fst e) (fst p x , j)) (check (snd (invEq (fst e) x)) q)

      abstract
        cases : (x : fst G) → Period 2 G x → pos (B.j x) ℤ[ H ]· y ≡ R.1g →
          (x ≡ A.1g) ⊎ (x ≡ pos m ℤ[ G ]· B.left)
        cases x t q with Z.cases (fst p x , send {n = 2} p x t)
        ... | inl a = inl (recover x q ∙ cong (fst i) (cong fst a) ∙ pres1 (snd i))
        ... | inr b = inr (recover x q ∙ cong (fst i) (cong fst b) ∙ homPresℤ· i fone (pos m))

open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import DyadicPowers using (dyadic; natural)
open import NuStarPrimary using (A; module P)
open import NuStarChoice using (ν*)
open import NuStarStable using (G₁₈)
open import EighteenMarked using (chart; first)
open import NineteenEtaAction using (Y; by-eta; formula)

import NineteenMarked as Mark
import NineteenExponent as N
import SixteenEtaCube as Cube
open import EtaStarChoice using (η*)
import EtaStarSecondProduct as Prior

midpoint = pos 4 ℤ[ A ]· ν*

private
  module G = GroupStr (snd A)
  u = dyadic Y 2 Mark.ξ
  abstract
    live : ¬ (u ≡ GroupStr.1g (snd Y))
    live p = Mark.long (sym (natural N.P.binary 2 Mark.ξ) ∙ cong (fst N.P.binary) p
      ∙ IsGroupHom.pres1 (snd N.P.binary))

  module Line = DetectedInvolution.At 6 4 refl {A} chart using (module Test)
  module Test = Line.Test {Y} u live using (cases)

abstract
  cases : (x : fst G₁₈) → Period 2 G₁₈ x → isInKer by-eta x →
    (fst P.binary x ≡ G.1g) ⊎ (fst P.binary x ≡ midpoint)
  cases x t q = Sum.map (λ a → a) (λ b → b ∙ cong (pos 4 ℤ[ A ]·_) first)
    (Test.cases (fst P.binary x) (send {n = 2} P.binary x t) (sym (formula x) ∙ q))

  only : (x : fst G₁₈) → Period 2 G₁₈ x → isInKer by-eta x →
    ¬ isInKer P.binary x → fst P.binary x ≡ midpoint
  only x t q p = Sum.rec (λ r → Empty.rec (p r)) (λ r → r) (cases x t q)

  eta-star : Prior.η*η² ≡ midpoint
  eta-star = only (fst Cube.pair η*) (Cube.twice η*) (Cube.vanishes η*) Prior.nonzero
