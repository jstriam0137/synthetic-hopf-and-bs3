{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodMooreComparison where

-- Turn a class detected by Sq¹ on the doubling cone into an EM
-- comparison. Use r + n internally so that raising r is judgmental.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Order
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
import SteenrodRightOne as Words

private module MooreExactComparison where
  -- An exactness argument common to mod-two Moore comparisons.
  -- On restriction, a relation is a right multiple of Sq¹. Such
  -- multiples upstairs are connecting classes from one degree down.
  open import Cubical.Data.Nat using (ℕ; suc; zero)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import BinaryFrames using (Two)
  open IsGroupHom

  module Fill {A B C : AbGroup ℓ-zero} (α : AbGroupHom A B) (p : AbGroupHom B C)
    (two : Two B) (base : isSurjective (compGroupHom α p))
    (fiber : (y : fst B) → isInKer p y → isInIm α y) where
    private module U = AbGroupStr (snd A)
    private module V = AbGroupStr (snd B)

    abstract
      full : isSurjective α
      full y = T.rec T.squash₁ step (base (fst p y))
        where
        step : (Σ[ z ∈ fst A ] fst p (fst α z) ≡ fst p y) → isInIm α y
        step (z , e) = T.map (λ w → fst w U.+ z , pres· (snd α) _ _
          ∙ cong (V._+ fst α z) (snd w) ∙ sym (V.+Assoc y (fst α z) (fst α z))
          ∙ cong (y V.+_) (two (fst α z)) ∙ V.+IdR y) (fiber (y V.+ fst α z) trivial)
          where
          trivial : isInKer p (y V.+ fst α z)
          trivial = pres· (snd p) y _ ∙ cong (AbGroupStr._+_ (snd C) (fst p y)) e
            ∙ sym (pres· (snd p) y y) ∙ cong (fst p) (two y) ∙ pres1 (snd p)

  module Compare (A B : ℕ → AbGroup ℓ-zero)
    (a : (r : ℕ) → AbGroupHom (Words.V r) (A r))
    (b : (r : ℕ) → AbGroupHom (Words.V r) (B r))
    (p : (r : ℕ) → AbGroupHom (B r) (A r))
    (δ : (r : ℕ) → AbGroupHom (A r) (B (suc r)))
    (two : (r : ℕ) → Two (B r))
    (low : isInjective (p 0))
    (mono : (r : ℕ) → isInjective (δ r))
    (exact : (r : ℕ) (y : fst (B (suc r))) → isInKer (p (suc r)) y → isInIm (δ r) y)
    (res : (r : ℕ) (v : fst (Words.V r)) → fst (p r) (fst (b r) v) ≡ fst (a r) v)
    (sq : (r : ℕ) (v : fst (Words.V r)) →
      fst (b (suc r)) (fst (Words.right r) v) ≡ fst (δ r) (fst (a r) v)) where

    module Bound (N : ℕ)
      (test : (r : ℕ) → r ≤ N → (v : fst (Words.V r)) → isInKer (a r) v → isInKer (Words.right r) v)
      where
      private
        sent : (r : ℕ) → r ≤ N → (v : fst (Words.V r)) → isInKer (b r) v → isInKer (Words.right r) v
        sent r h v e = test r h v
          (sym (res r v) ∙ cong (fst (p r)) e ∙ pres1 (snd (p r)))

      abstract
        injective : (r : ℕ) → r ≤ N → isInjective (b r)
        injective zero h v e = Words.bottom v (sent zero h v e)
        injective (suc r) h v e = sym restored ∙ test r (≤-trans ≤-sucℕ h) w
          (mono r _ (sym (sq r w) ∙ cong (fst (b (suc r))) restored ∙ e))
          where
          w : fst (Words.V r)
          w = fst (Words.remove r) v
          restored : fst (Words.right r) w ≡ v
          restored = Words.exact r v (sent (suc r) h v e)

    module Span (N : ℕ) (full : (r : ℕ) → r ≤ N → isSurjective (a r)) where
      private
        covers : (r : ℕ) → r ≤ N → (y : fst (B r)) → isInKer (p r) y → isInIm (b r) y
        covers zero h y e = T.∣ Words.G.0g 0 , pres1 (snd (b 0)) ∙ sym (low y e) ∣₁
        covers (suc r) h y e = T.rec T.squash₁ (λ u →
          T.map (λ v → fst (Words.right r) (fst v) ,
            sq r (fst v) ∙ cong (fst (δ r)) (snd v) ∙ snd u)
            (full r (≤-trans ≤-sucℕ h) (fst u))) (exact r y e)

      abstract
        surjective : (r : ℕ) → r ≤ N → isSurjective (b r)
        surjective r h = Fill.full (b r) (p r) (two r)
          (λ x → T.map (λ v → fst v , res r (fst v) ∙ snd v) (full r h x)) (covers r h)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective; isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import AdamsTerms using (H; module At)
open import SteenrodOnClasses using (first; module AtClass; module Append)
import SteenrodTransport as Move
module Algebra = MooreExactComparison
import SuspensionDoubling as Double
open IsGroupHom

module Cone (n : ℕ) (X : Pointed₀)
  (a : coHomRed (suc n) ℤ/2 (Double.At.S X))
  (low : (x : coHomRed n ℤ/2 (Double.At.S X)) → x ≡ 0ₕ∙ n) where
  module D = Double.At X
  open D using (S; double)
  module E (r : ℕ) = LES.Sequence double ℤ/2 (suc (r + n))
  module L = LES.Sequence double ℤ/2 n
  C = L.C.Cofiber
  q = L.C.quotient
  private module A = AtClass S (suc n) a

  module Class (y : coHomRed (suc n) ℤ/2 C) (extends : coHomFun∙ (suc n) q y ≡ a)
    (square : fst (first {C} (suc n)) y ≡ fst (E.connecting 0) a) where
    module B = AtClass C (suc n) y
    private
      d : ℕ → ℕ
      d r = suc (r + n)
      p : (r : ℕ) → AbGroupHom (H C (d r)) (H S (d r))
      p r = coHomHom∙ {G = ℤ/2} (d r) q

      bottom : isInjective (p 0)
      bottom x e = T.rec (ST.squash₂ _ _) (λ v → sym (snd v)
        ∙ cong (fst L.connecting) (low (fst v)) ∙ pres1 (snd L.connecting))
        (L.kernel-quotient-image-connecting x e)

      res : (r : ℕ) (v : fst (Words.V r)) →
        fst (p r) (fst (B.act r (r + n)) v) ≡ fst (A.act r (r + n)) v
      res r v = Move.Along.natural q (suc n) y r (r + n) (cong suc (+-comm n r)) v
        ∙ cong (λ z → fst (AtClass.act S (suc n) z r (r + n)) v) extends

      incidence : (r : ℕ) (v : fst (Words.V r)) →
        fst (B.act (suc r) (d r)) (fst (Words.right r) v)
        ≡ fst (E.connecting r) (fst (A.act r (r + n)) v)
      incidence r v = Append.right C (suc n) y r (d r) v
        ∙ cong (λ z → fst (AtClass.act C (2 + n) z r (d r)) v) square
        ∙ sym (Move.Raise.natural {S} {C} (d r) (Move.connecting double (d r)) (suc n)
          (suc-≤-suc ≤SumRight) a r (r + n) (cong suc (+-comm n r)) ≤-refl v)

      module M = Algebra.Compare (λ r → H S (d r)) (λ r → H C (d r))
        (λ r → A.act r (r + n)) (λ r → B.act r (r + n)) p E.connecting
        (λ r → At.red-two C (d r)) bottom
        (λ r → E.connecting-injective-if-restriction-zero r (D.Binary.zero-mod-two (r + n)))
        E.kernel-quotient-image-connecting res incidence

    abstract
      onto : (N : ℕ) → ((r : ℕ) → r ≤ N → isSurjective (A.act r (n + r))) →
        (r : ℕ) → r ≤ N → isSurjective (B.act r (n + r))
      onto N h r b = subst (λ u → isSurjective (B.act r u)) (+-comm r n)
        (M.Span.surjective N (λ j k → subst (λ u → isSurjective (A.act j u))
           (+-comm n j) (h j k)) r b)

      mono : (N : ℕ) → ((r : ℕ) → r ≤ N → (v : fst (Words.V r)) →
          isInKer (A.act r (n + r)) v → isInKer (Words.right r) v) →
        (r : ℕ) → r ≤ N → isInjective (B.act r (n + r))
      mono N h r b = subst (λ u → isInjective (B.act r u)) (+-comm r n)
        (M.Bound.injective N (λ j k v → subst
          (λ u → isInKer (A.act j u) v → isInKer (Words.right j) v) (+-comm n j) (h j k v)) r b)
