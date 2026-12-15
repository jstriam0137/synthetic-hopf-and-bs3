{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeTestEta where

module Covariant where
  -- The kernel of q : Cη → S¹² in the excision range comes from S¹⁰.
  -- At π₁₅ it vanishes by the stable fifth stem. At π₁₈ we retain the
  -- actual image statement, including the prescribed pointed inclusion.

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (fiber; invEq; retEq)
  open import Cubical.Foundations.GroupoidLaws using (lUnit)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  open import Cubical.HITs.Susp using (north)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isMono)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  open import StemSeven.PairCollapse using (inc; collapse; module Under)
  open import StableStems.Vanishing using (fifth-stem)
  import SyntheticGeometry.Cellular.HomotopyDimension as Dim

  -- Blakers–Massey supplies free lifts over the base of a cofiber.
  -- Connectedness of the attaching map allows us to retain the chosen
  -- basepoints. Use this once for η and once for the inclusion into Cη.
  private
    module Excision {A B : Pointed₀} (f : A →∙ B)
      (source : isConnected 11 (typ A)) (connected : isConnectedFun 10 (fst f)) where
      j = fst f
      module BM = BlakersMassey□ (λ (_ : typ A) → tt) j 10 9
        (isConnected→isConnectedFun _ source) connected

      module Range (n : ℕ) (r : suc (suc n) ≤ 19) where
        Image : π' (suc n) B → Type₀
        Image x = PT.∥ Σ[ z ∈ π' (suc n) A ] (fst (π'∘∙Hom n f) z ≡ x) ∥₁

        abstract
          -- A free lift gives a pointed factorization with a moving
          -- basepoint. Move the entire pair (point, path) in the fiber of j.
          via : (u : S₊∙ (suc n) →∙ B) (z : S₊ (suc n) → typ A) →
            ((x : S₊ (suc n)) → j (z x) ≡ fst u x) → Image ST.∣ u ∣₂
          via u z h = Tr.rec PT.squash₁ (λ p → PT.∣ subst Factor p start ∣₁)
            (fst (isConnectedPath 1 (isConnectedSubtr' 8 2 (connected (pt B)))
              (b , v ∙ snd u) (pt A , snd f)))
            where
            b : typ A
            b = z (ptSn (suc n))
            v : j b ≡ fst u (ptSn (suc n))
            v = h (ptSn (suc n))
            g : (typ A , b) →∙ B
            g = j , v ∙ snd u
            Factor : fiber j (pt B) → Type₀
            Factor (a , p) = Σ[ y ∈ π' (suc n) (typ A , a) ]
              (fst (π'∘∙Hom {A = typ A , a} {B = B} n (j , p)) y ≡ ST.∣ u ∣₂)
            z∙ : S₊∙ (suc n) →∙ (typ A , b)
            z∙ = z , refl
            match : g ∘∙ z∙ ≡ u
            match = ΣPathP (funExt h , (sym (lUnit (v ∙ snd u)) ◁ λ t → compPath-filler' v (snd u) (~ t)))
            start : Factor (b , v ∙ snd u)
            start = ST.∣ z∙ ∣₂ , cong ST.∣_∣₂ match

          factor : (u : S₊∙ (suc n) →∙ B) →
            ((x : S₊ (suc n)) → Path (P.cofib j) (P.inl tt) (P.inr (fst u x))) →
            Image ST.∣ u ∣₂
          factor u p = PT.rec PT.squash₁
            (λ h → via u (λ x → fst (h x)) (λ x → cong (snd ∘ fst) (snd (h x))))
            (Dim.sphere (suc n) (λ x → fiber BM.toPullback ((tt , fst u x) , p x))
              (λ x → isConnectedFun≤ _ _ _ r BM.isConnected-toPullback ((tt , fst u x) , p x)))

          exact : (x : π' (suc n) B) →
            fst (π'∘∙Hom n (PointedArrow.quotient f)) x ≡ 1π' (suc n) → Image x
          exact = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → PT.squash₁))) λ u p →
            PT.rec PT.squash₁ (λ null → factor u (λ x → sym (cong (λ t → fst t x) null)))
              (Iso.fun (ST.PathIdTrunc₀Iso {a = PointedArrow.quotient f ∘∙ u} {b = const∙ _ _}) p)

  module On (η : S₊∙ 11 →∙ S₊∙ 10) where
    private
      C = P.cofib∙ (fst η)
      i = PointedArrow.quotient η

    q : C →∙ S₊∙ 12
    q = connecting∙ (fst η)

    private
      j = inc (fst η)
      connected : isConnectedFun 12 j
      connected = inrConnected _ (λ _ → tt) (fst η)
        (isConnected→isConnectedFun _ (sphereConnected 11))

      connected-η : isConnectedFun 10 (fst η)
      connected-η = isConnectedFunCancel' (fst η) (λ _ → tt) 10
        (isConnected→isConnectedFun _ (sphereConnected 10))
        (isConnected→isConnectedFun _ (isConnectedSubtr 10 2 (sphereConnected 11)))

      module Bottom = Excision η (isConnectedSubtr 11 1 (sphereConnected 11)) connected-η
      module Upper = Excision i (sphereConnected 10) (isConnectedFunSubtr 10 2 j connected)

      e = Under.sphere (fst η)

      agrees : (x : typ C) → fst q x ≡ collapse x
      agrees (P.inl tt) = refl
      agrees (P.inr _) = refl
      agrees (P.push _ t) = refl

      abstract
        raise : (x : typ C) → fst e (P.inl tt) ≡ fst q x →
          Path (P.cofib j) (P.inl tt) (P.inr x)
        raise x p = sym (retEq e _) ∙ cong (invEq e)
          (p ∙ agrees x ∙ sym (Under.law (fst η) x)) ∙ retEq e _

      module Range (n : ℕ) (r : suc (suc n) ≤ 19) where
        open Upper.Range n r using (Image; factor)
        abstract
          lift : (u : S₊∙ (suc n) →∙ C) →
            q ∘∙ u ≡ const∙ _ _ → Image ST.∣ u ∣₂
          lift u null = Tr.rec PT.squash₁
            (λ p → factor u (λ x → raise (fst u x) (p ∙ sym (cong (λ f → fst f x) null))))
            (fst (isConnectedPath 1 (isConnectedSubtr' 11 2 (sphereConnected 12))
              (fst e (P.inl tt)) north))

          exact : (x : π' (suc n) C) → fst (π'∘∙Hom n q) x ≡ 1π' (suc n) → Image x
          exact = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → PT.squash₁))) λ u p →
            PT.rec PT.squash₁ (lift u)
              (Iso.fun (ST.PathIdTrunc₀Iso {a = q ∘∙ u} {b = const∙ _ _}) p)

    abstract
      injective : isInjective (π'∘∙Hom 14 q)
      injective x p = PT.rec (ST.squash₂ _ _)
        (λ { (z , eq) → sym eq ∙ cong (fst (π'∘∙Hom 14 i))
          (isContr→isProp (fifth-stem 3) z (1π' 15)) ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 14 i)) })
        (Range.exact 14 (3 , refl) x p)

      mono : isMono (π'∘∙Hom 14 q)
      mono = isInjective→isMono (π'∘∙Hom 14 q) injective

      image : (x : π' 18 C) → fst (π'∘∙Hom 17 q) x ≡ 1π' 18 →
        PT.∥ Σ[ z ∈ π' 18 (S₊∙ 10) ] (fst (π'∘∙Hom 17 i) z ≡ x) ∥₁
      image = Range.exact 17 (0 , refl)

      bottom-image : (x : π' 18 (S₊∙ 10)) → fst (π'∘∙Hom 17 i) x ≡ 1π' 18 →
        PT.∥ Σ[ z ∈ π' 18 (S₊∙ 11) ] (fst (π'∘∙Hom 17 η) z ≡ x) ∥₁
      bottom-image = Bottom.Range.exact 17 (0 , refl)

-- The two-cell complex Cη₁₆ gives a test for membership in ⟨ση⟩.
-- Precomposing x with its collapse Cη₁₆ → S¹⁸ kills exactly 0 and ση.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
import StemSeven.Cyclic120 as Cyclic
import StemSeven.EtaPre as Pre
open import Puppe using (Maps; module Boundary)

-- For a map from a cyclic group, the image of its generator
-- determines the image of every element. Here only parity survives.
module Parity {G H : Group₀} (e : GroupEquiv (ℤGroup/ 240) G) (f : GroupHom G H)
  (z : fst H) (image : fst f (fst (fst e) (1 , tt)) ≡ z)
  (two : pos 2 ℤ[ H ]· z ≡ GroupStr.1g (snd H)) where
  module C = Cyclic.Chart 239 G e
  open GroupStr (snd H)

  Either : fst H → Type₀
  Either x = (x ≡ 1g) ⊎ (x ≡ z)

  next : (x : fst H) → Either x → Either (z · x)
  next x (inl p) = inr (cong (z ·_) p ∙ ·IdR z)
  next x (inr p) = inl (cong (z ·_) (p ∙ sym (·IdR z)) ∙ two)

  multiple : (n : ℕ) → Either (pos n ℤ[ H ]· z)
  multiple zero = inl refl
  multiple (suc n) = next _ (multiple n)

  cases : (x : fst G) → Either (fst f x)
  cases x = subst Either
    (cong (pos k ℤ[ H ]·_) (sym image)
      ∙ sym (homPresℤ· f C.generator (pos k)) ∙ cong (fst f) (C.generates x))
    (multiple k)
    where k = fst (invEq (fst e) x)

-- Separate the exactness and cyclic group arguments from the construction
-- of the stable seventh stem, so the proof also works with any marked chart.
module Criterion (α : S₊∙ 17 →∙ S₊∙ 16) (σ : S₊∙ 17 →∙ S₊∙ 10)
  (e : GroupEquiv (ℤGroup/ 240) (π'Gr 16 (S₊∙ 10)))
  (marked : fst (fst e) (1 , tt) ≡ ∣ σ ∣₂)
  (nz : ¬ (∣ σ ∘∙ suspMap 16 α ∣₂ ≡ 1π' 18))
  (two : pos 2 ℤ[ π'Gr 17 (S₊∙ 10) ]· ∣ σ ∘∙ suspMap 16 α ∣₂ ≡ 1π' 18) where
  private
    Y = S₊∙ 10
    module B = Boundary α Y
    pre = Pre.With.At.by α Y
    z = ∣ σ ∘∙ suspMap 16 α ∣₂
    module D = Parity e pre z (cong (fst pre) marked) two

    normal : (y : π' 17 Y) → B.suspend y ≡ fst pre y
    normal y = cong (λ k → ST.map (_∘∙ k) y) (Pre.With.to-normal α)

  collapse : cofib∙ (fst α) →∙ S₊∙ 18
  collapse = connecting∙ (fst α)

  test : π' 18 Y → Maps (cofib∙ (fst α)) Y
  test = ST.map (_∘∙ collapse)

  Null Cases : π' 18 Y → Type₀
  Null x = test x ≡ ∣ const∙ _ _ ∣₂
  Cases x = (x ≡ 1π' 18) ⊎ (x ≡ z)

  abstract
    null→cases : (x : π' 18 Y) → Null x → Cases x
    null→cases x p = PT.rec
      (isProp⊎ (ST.squash₂ _ _) (ST.squash₂ _ _) (λ a b → nz (sym b ∙ a)))
      (λ { (y , q) → subst Cases (sym (normal y) ∙ q) (D.cases y) }) (B.to-image x p)

    cases→null : (x : π' 18 Y) → Cases x → Null x
    cases→null x (inl p) = B.to-null x
      PT.∣ 1π' 17 , normal (1π' 17) ∙ IsGroupHom.pres1 (snd pre) ∙ sym p ∣₁
    cases→null x (inr p) = B.to-null x PT.∣ ∣ σ ∣₂ , normal ∣ σ ∣₂ ∙ sym p ∣₁

open import HopfProducts using (module Suspensions)
open import MarkedProducts using (ση-nonzero; twice-ση)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StableStems.SeventhRange using (projection)

η₁₆ : S₊∙ 17 →∙ S₊∙ 16
η₁₆ = Suspensions.marked 1 HopfMap 13

open Criterion η₁₆ (projection 1) (seventh-stem 1) (seventh-stem-at-one 1)
  ση-nonzero twice-ση public
