{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesSuspension where

-- Surjectivity one degree above a known suspension kernel.
-- The two range bounds are those of the first James attachment.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInjective; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; isPropIsSurjective; compGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import StemThree.FiniteFamilyBound using (Bound)
import StemSeven.LowerRims as Rims
import NineKernel as Kernel

-- If f has infinite order, postcomposition by f is injective on
-- self-maps of its source sphere. This also applies to other attachments.
module Integral {Y : Pointed₀} (k : ℕ) (f : S₊∙ (suc k) →∙ Y) where
  private
    e = degree-basis k
    F = π'∘∙Hom k f
    A = π'Gr k Y
    column = compGroupHom (GroupEquiv→GroupHom e) F

  abstract
    value : (z : ℤ) → fst column z ≡ z ℤ[ A ]· ST.∣ f ∣₂
    value z = cong (fst column) (sym (rUnitℤ·ℤ z))
      ∙ homPresℤ· column (pos 1) z
      ∙ cong (z ℤ[ A ]·_) (cong (fst F) (degree-basis-at-one k)
        ∙ cong ST.∣_∣₂ (∘∙-idˡ f))

    injective : ((z : ℤ) → z ℤ[ A ]· ST.∣ f ∣₂ ≡ 1π' (suc k) → z ≡ pos 0) →
      isInjective F
    injective infinite x p = sym q ∙ cong (fst (fst e))
      (infinite z (sym (value z) ∙ cong (fst F) q ∙ p)) ∙ IsGroupHom.pres1 (snd e)
      where
      z : ℤ
      z = invEq (fst e) x
      q : fst (fst e) z ≡ x
      q = secEq (fst e) x

-- Let d = r + 2 and m = n + 2. Compare the kernel at πₘ(Sᵈ)
-- with surjectivity at πₘ₊₁(Sᵈ). The column is composition with
-- the Whitehead square on πₘ(S²ᵈ⁻¹).
module Next (r n : ℕ) where
  module J = Kernel.James r
  module M = J.M
  module Previous = J.Degree n
  module Current = J.Degree (suc n)
  m = suc (suc n)
  E = Current.E
  open Previous public using (attaching)

  module InRange (read : m + 2 ≤ 3 · M.d) (rim : m + 1 ≤ M.t) where
    private module R = Rims.At r (suc n) rim (subst (_≤ 3 · M.d) (+-suc m 1) read)

    abstract
      onto : isInjective attaching → isSurjective E
      onto inj = R.onto (λ a p → inj a (sym (Previous.agrees a) ∙ p))

      -- For an attaching group of size at most two it suffices to
      -- exhibit a nontrivial kernel class, without choosing its lift.
      from-kernel : Bound 2 (π' m (S₊∙ M.s)) →
        (x : π' m M.X) → isInKer Previous.E x → ¬ (x ≡ 1π' m) → isSurjective E
      from-kernel small x killed nz = T.rec (isPropIsSurjective E)
        (λ { (a , p) → R.detect small a (λ q → nz (sym p ∙ sym (Previous.agrees a) ∙ q)) })
        (Previous.preimage read rim x killed)
