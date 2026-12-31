{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenEightKernel where

-- Compare the James boundary with the Whitehead square after
-- three suspensions. Equality in the order estimate makes the
-- full binary summand of the eleventh stem visible in the kernel.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module BinaryComparedImage where
  -- A cover of the comparison image by elements of 2-power
  -- order lifts through a comparison monic on such elements.
  open import Cubical.Data.Nat using (ℕ; _+_; _^_)
  open import Cubical.Data.Nat.Order using (≤SumLeft; ≤SumRight)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import StemSeven.TorsionTransfer using (Comm)
  open import ThreeByThree using (Period)
  open import KernelLabels using (restricted; widen)

  module At {G H : Group₀} (c : Comm G) (f : GroupHom G H)
    (mono : (r : ℕ) → isMono (restricted c f r)) where
    abstract
      agree : (r s : ℕ) (x y : fst G) → Period (2 ^ r) G x → Period (2 ^ s) G y →
        fst f x ≡ fst f y → x ≡ y
      agree r s x y p q t = cong fst (mono (r + s)
        {x = x , widen G r (r + s) ≤SumLeft x p} {y = y , widen G s (r + s) ≤SumRight y q} t)

      recover : {K : Type₀} (d : K → fst G) (s : ℕ) →
        ((j : K) → Period (2 ^ s) G (d j)) → (r : ℕ) (x : fst G) → Period (2 ^ r) G x →
        T.∥ Σ[ j ∈ K ] fst f (d j) ≡ fst f x ∥₁ → T.∥ Σ[ j ∈ K ] d j ≡ x ∥₁
      recover d s order r x p = T.map (λ { (j , t) → j , agree s r _ x (order j) p t })

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.BoundTransfers using (fin-bound)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import EightLetterComparison using (James; Agreement; extension)
open import EighteenEightBound using (A₈; c₈; E₈; module U₈; module On; module R; finite)
open import EighteenLowerBounds using (nine)
open import EighteenOrders using (module Counts)
import AdjointWhiteheadImage

import BinaryFullKernel
import NineKernel

module J = AdjointWhiteheadImage.At 6
P = π'∘∙Hom 25 J.W.w
line = compGroupHom U₈.line P
private
  module A = U₈.At (inverse 63 2 32 1 refl)
  module K = BinaryFullKernel.At c₈ E₈ 15 8 Counts.X.eight (R.via 16 nine) using (monic)
  module S = Stem 11
  triple = compGroupEquiv (S.step 1) (compGroupEquiv (S.step 2) (S.step 3))

  module Given (h : James) (a : Agreement h) where
    module V = On h a using (module J; module M)
    module B = V.J

    private
      abstract
        low : isSurjective (B.G.A→B 14)
        low y = B.G.Ker-B→fib⊂Im-A→B 13 y (isContr→isProp B.fourteen _ _)
        onto : isSurjective (GroupEquiv→GroupHom triple)
        onto y = T.∣ invEq (fst triple) y , secEq (fst triple) y ∣₁

    module C = J.On h B.j (λ _ → refl) low using (module Degree)
    module D = C.Degree 24 onto using (kernel; pair)
    module X = BinaryComparedImage.At c₈ V.M.i (V.M.Count.monic finite)
    abstract
      kernel : (r : ℕ) (x : fst A₈) → Period (2 ^ r) A₈ x → isInKer E₈ x → isInIm line x
      kernel r x t z = X.recover (fst line) 3 (λ i → send {n = 8} P _ (U₈.member i)) r x t
        (A.binary (π'-comm 24 {A = S₊∙ 15}) D.pair r _
          (send {n = 2 ^ r} V.M.i x t) (D.kernel x z))

abstract
  kernel : (r : ℕ) (x : fst A₈) → Period (2 ^ r) A₈ x → isInKer E₈ x → isInIm line x
  kernel r x t z = T.rec T.squash₁ (λ { (h , p) → Given.kernel h p r x t z }) extension

  mono : isInjective line
  mono = K.monic line (fin-bound 8) kernel

  killed : (i : fst U₈.C) → isInKer E₈ (fst line i)
  killed i = NineKernel.James.Degree.killed 6 24 (fst U₈.line i)
