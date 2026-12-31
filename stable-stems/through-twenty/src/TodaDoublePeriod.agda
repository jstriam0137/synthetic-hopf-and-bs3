{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaDoublePeriod where

-- An order-two test for ⟨f,2g,h⟩. Shuffle multiplication by 2
-- into f⟨2g,h,2⟩. Its indeterminacy disappears after applying f,
-- and one value factors through fg. No choice of nulls is retained.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFunIdFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import DyadicPowers using (module Op)
open import FiniteBinaryExtensions using (Two)
open import DoubledCone using (module LevelAt)
import StemSeven.EtaPre as Pre
import NineSpectrumShuffle as Shuffle
import Toda
import TodaCoset
import TodaPostcomposition
open ST using (∣_∣₂)
open IsGroupHom

module Degree (n : ℕ) where
  module A = LevelAt n
  module B = LevelAt (suc n)
  E = suspMapπ'Hom {A = A.S} (suc n)

  abstract
    suspended : ∣ suspMap (suc n) A.two ∣₂ ≡ ∣ B.two ∣₂
    suspended = pres· (snd E) i i ∙ cong₂ (GroupStr._·_ (snd (π'Gr (2 + n) B.S))) e e
      where
      i : π' (2 + n) A.S
      i = ∣ idfun∙ A.S ∣₂
      e : fst E i ≡ ∣ idfun∙ B.S ∣₂
      e = cong ∣_∣₂ (sym (Pre.With.to-normal (idfun∙ A.S)) ∙ ΣPathP (suspFunIdFun , refl))

    action : {D : Pointed₀} (x : π' (3 + n) D) →
      ST.map (_∘∙ suspMap (suc n) A.two) x ≡ Op.twice (π'Gr (2 + n) D) x
    action = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst (π'∘∙Hom (2 + n) u)) suspended ∙ cong ∣_∣₂ (B.double u)

module At (n : ℕ) {B D : Pointed₀} (f : B →∙ D) (g : S₊∙ (2 + n) →∙ B)
  (h : S₊∙ (3 + n) →∙ S₊∙ (2 + n)) where
  module A = LevelAt n
  module C = LevelAt (suc n)
  a = g ∘∙ A.two
  private module J = Shuffle.At f a h C.two
  module M = Toda.Triple A.two h C.two
  open J.L public using (InBracket)
  post = π'∘∙Hom (3 + n) f
  inner = π'∘∙Hom (3 + n) g
  pair = π'∘∙Hom (3 + n) (f ∘∙ g)
  module X = Op (π'Gr (3 + n) D)
  private
    module R = TodaCoset.For a h C.two
    module U = TodaPostcomposition.Along g A.two a refl h C.two using (post)

    vanish : J.L.Left → (x : fst R.R) → isInKer post (fst R.post x)
    vanish p = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (sym (∘∙-assoc f a u) ∙ cong (_∘∙ u) p ∙ ΣPathP (refl , sym (rUnit refl)))

    commute : (x : fst R.R) → fst post (fst inner x) ≡ fst pair x
    commute = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (sym (∘∙-assoc f g u))

  -- Only vanishing after f is needed for either error term.
  module Test (conn : isConnected 3 (typ D))
    (left : T.∥ M.Left ∥₁) (right : T.∥ M.Right ∥₁)
    (period : Two R.L) (zero : (x : fst R.R) → isInKer pair x) where
    private
      before : (x : fst R.L) → isInKer post (fst R.pre x)
      before x = cong (fst post) (Degree.action (suc n) x ∙ period x) ∙ pres1 (snd post)

      module On (p : J.L.Left) where
        module Q = R.Read post before (vanish p) using (independent)
        read : (x : fst R.G) → J.R.InBracket x → R.B.K.Candidate
        read x m = x , subst (λ u → u) (R.B.agree x) m

        kills : (q : J.R.Left) (r : J.R.Right) → isInKer post (J.R.value q r)
        kills q r = T.rec (X.is-set _ _) (λ l →
          Q.independent (read _ T.∣ q , r , refl ∣₁)
            (read _ (U.post l r)) ∙ commute (M.value l r) ∙ zero (M.value l r)) left

    abstract
      twice : (x : J.L.Target) → J.L.InBracket x → X.twice x ≡ X.1g
      twice x m = sym (Degree.action (suc n) x) ∙ T.rec2 (X.is-set _ _)
        (λ { (p , q , e) r → cong (ST.map (_∘∙ suspMap (2 + n) C.two)) (sym e)
          ∙ J.With.shuffle p q r conn ∙ cong (GroupStr.inv (snd (π'Gr (3 + n) D))) (On.kills p q r)
          ∙ GroupTheory.inv1g (π'Gr (3 + n) D) }) m right

  -- On a suspension the same exponent-two relation gives both
  -- adjacent nullhomotopies, without fixing their representatives.
  module Suspended (b : S₊∙ (2 + n) →∙ S₊∙ (suc n)) (e : suspMap (suc n) b ≡ h) where
    private module L = A.At.Suspended (idfun∙ A.S) (idfun∙ A.S) h b e

    abstract
      twice : isConnected 3 (typ D) → Op.twice (π'Gr (2 + n) A.S) ∣ h ∣₂ ≡ 1π' (3 + n) →
        Two R.L → ((x : fst R.R) → isInKer pair x) →
        (x : J.L.Target) → J.L.InBracket x → X.twice x ≡ X.1g
      twice c p = Test.twice c
        (Iso.fun ST.PathIdTrunc₀Iso (L.slide ∙ p))
        (Iso.fun ST.PathIdTrunc₀Iso (cong ∣_∣₂ (C.double h) ∙ p))
