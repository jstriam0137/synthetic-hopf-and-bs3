{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaFourFibre where

-- For S⁴ the unit handles degrees 0 through 6. Above that only the nonzero
-- columns occur in degrees eight, twelve and sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import FiveRestriction using (U; V; module Extend)
import FiveVanishNine as Nine
import FiveVanish as Five
import OddJames as O
import SuspensionColumns as Columns

module Range (h : U → V) (A : AbGroup ℓ-zero) where
  private
    module C = Columns.For.On (S₊∙ 4) V
      (isConnectedSubtr 3 6 (isConnectedPath 9 (sphereConnected 9) _ _)) h A
    module I = C.Initial 6 (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4))
      (isConnectedSubtr 8 1 (isConnectedPath 9 (sphereConnected 9) _ _))
    module N = Nine.On A
    module O₄ = O.On A

    off : (n : ℕ) → isContr (N.H (4 + n)) → isContr (N.H n)
      → isContr S.∥ (U → EM A (4 + n)) ∥₂ → isEquiv (C.column (4 + n))
    off n p q = C.vanishing (4 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O₄.sphere 4 n)) q)

    abstract
      first : C.Below 7
      first = I.through , off 3 (N.away 0 6 0 refl) (N.away 0 2 4 refl) (O₄.five 3)

      next : isEquiv (C.column 8) → C.Below 11
      next eight = ((((first , eight) ,
        off 5 (N.away 1 0 6 refl) (N.away 0 4 2 refl) (O₄.five 4)) ,
        off 6 (N.away 1 1 5 refl) (N.away 0 5 1 refl) (Five.On.degree A 2)) ,
        off 7 (N.away 1 2 4 refl) (N.away 0 6 0 refl) (O₄.five 5))

      last : C.Below 11 → isEquiv (C.column 12) → C.Below 15
      last rest twelve = ((((rest , twelve) ,
        off 9 (N.away 1 4 2 refl) (N.away 1 0 6 refl) (O₄.five 6)) ,
        off 10 (N.away 1 5 1 refl) (N.away 1 1 5 refl) (Five.On.degree A 3)) ,
        off 11 (N.away 1 6 0 refl) (N.away 1 2 4 refl) (O₄.five 7))

  abstract
    embedding : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEmbedding (Extend.compare A 17 h)
    embedding eight twelve sixteen = C.embedding 17 ((last (next eight) twelve , sixteen) ,
      off 13 (N.away 2 0 6 refl) (N.away 1 4 2 refl) (O₄.five 8))

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; botᵣIso; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.LES using (module π'LES)
import Cubical.HITs.PropositionalTruncation as T
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre; down)
open import FiveFibre using (James; Agreement)
import FiveFibre
import FiveFibreCore
import FiveRestriction as R
import FiveColumns
import JamesSixteen
import NineJamesDetection as Detection

module On (h : James) (p : Agreement h) where
  module F = π'LES h
  open FiveFibre.On h p using (j; connected)
  module G = π'LES j
  include = G.A→B 14
  project = F.fib→A 14
  B = π'Gr 14 G.fib
  E = suspMapπ'Hom {A = S₊∙ 4} 14
  private
    adj = S.setTruncIso (botᵣIso {A = S₊∙ 4} 15)

    abstract
      acyclic : Mod 2 G.fib 15
      acyclic A two = fibre (fst j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) A 15
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl) A 16
          (Range.embedding (fst h) A (FiveColumns.On.eight h p A two)
            (FiveColumns.On.twelve h p A two) (JamesSixteen.On.sixteen h p A two)))) (pt F.fib)

      square : (x : fst (π'Gr 14 (S₊∙ 4))) → fst E x ≡ Iso.fun adj (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 14 u)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

  abstract
    halves : (x : fst B) → T.∥ Σ[ v ∈ fst B ] pos 2 ℤ[ B ]· v ≡ x ∥₁
    halves = Detection.For.halves G.fib (isConnectedSubtr 4 3 connected) 12 acyclic

    boundary : (x : fst (π'Gr 14 (S₊∙ 4))) → isInKer E x →
      isInIm (F.B→fib 14) (fst include x)
    boundary x e = F.Ker-fib→A⊂Im-B→fib 14 (fst include x) (isoFunInjective adj _ _
        (sym (square x) ∙ e ∙ sym (IsGroupHom.pres1 (snd E)) ∙ square _)
        ∙ cong (fst project) (IsGroupHom.pres1 (snd include)) ∙ IsGroupHom.pres1 (snd project))

    halves₁₃ : (x : fst (π'Gr 12 G.fib)) →
      T.∥ Σ[ v ∈ fst (π'Gr 12 G.fib) ] pos 2 ℤ[ π'Gr 12 G.fib ]· v ≡ x ∥₁
    halves₁₃ = Detection.For.halves G.fib (isConnectedSubtr 4 3 connected) 10
      (λ A k → down A 13 (down A 14 (acyclic A k)))

    halves₆ : (x : fst (π'Gr 5 G.fib)) →
      T.∥ Σ[ v ∈ fst (π'Gr 5 G.fib) ] pos 2 ℤ[ π'Gr 5 G.fib ]· v ≡ x ∥₁
    halves₆ = Detection.For.halves G.fib (isConnectedSubtr 4 3 connected) 3
      (λ A k → down A 6 (down A 7 (down A 8 (down A 9 (down A 10
        (down A 11 (down A 12 (down A 13 (down A 14 (acyclic A k))))))))))
