{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CirclePostExcision where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- Keep track of images in π₂₈(S¹⁵) through the individual pairs.
-- This allows a nontrivial initial source with zero image.
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import Cubical.HITs.Truncation as Tr
open import StemSeven.PairCollapse using (pair)
open import StemSeven.NineRunExcision using (up; quotient)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import CircleLayer using (S)
import CircleLayer as Base
import LongMoorePairs as Old

open import ScaledExcision using (Small; move)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import CirclePairBounds using (Incidence)
open import ThirteenJames using (Stable)
import CircleFirstPair
import MooreCounts

Through : ℕ → ℕ → Pointed₀ → Type₀
Through d n X = (f : X →∙ S₊∙ 15) →
  ImageBound n (fst (π'∘∙Hom 27 f) ∘ (pos d ℤ[ π'Gr 27 X ]·_))

abstract
  transport-start : {X : Pointed₀} (Y : Pointed₀) → typ X ≃ typ Y → isConnected 2 (typ Y) →
    Through 1 1 Y → Through 1 1 X
  transport-start {X} Y e c p = subst (λ Z → (z : Z) → Through 1 1 (Z , z)) (sym (ua e))
    (λ y → Tr.rec (isPropΠ λ _ → isPropImageBound _ _) (λ q → subst (λ z → Through 1 1 (typ Y , z)) q p)
      (fst (isConnectedPath 1 c (pt Y) y))) (pt X)

  first : (u : S₊ 3 → S₊ 3) → Incidence 2 u 2 → Through 1 1 (S (P.cofib u))
  first u inc = transport-start {X = S (P.cofib u)} (P.cofib∙ (up 13 u)) (invEquiv (quotient 13 u (idEquiv _)))
    (isConnectedSubtr 2 3 (Old.bottom 11 (up 13 u)))
    (λ f → MooreCounts.constant {G = Stable} (fst (π'∘∙Hom 27 f) ∘ (pos 1 ℤ[ π'Gr 27 (P.cofib∙ (up 13 u)) ]·_)) (λ x → CircleFirstPair.On.zero u inc f (pos 1 ℤ[ π'Gr 27 (P.cofib∙ (up 13 u)) ]· x)))

module Sequence {X Y : Pointed₀} {C : Group₀} (j : X →∙ Y) (q : GroupHom (π'Gr 27 Y) C)
    (exact : (x : π' 28 Y) → isInKer q x → isInIm (π'∘∙Hom 27 j) x) where
  private
    A = π'Gr 27 X
    B = π'Gr 27 Y
    i = π'∘∙Hom 27 j
    s = Torsion.scale B (π'-comm 26 {A = Y})
    abstract
      natural : (f : Y →∙ S₊∙ 15) (x : fst A) →
        fst (π'∘∙Hom 27 (f ∘∙ j)) x ≡ fst (π'∘∙Hom 27 f) (fst i x)
      natural f = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂ (∘∙-assoc f j g)

  abstract
    combine : (d e l h : ℕ) → Through d l X → Small e h C → Through (d · e) (h · l) Y
    combine d e l h low high f = extension H Q above below
      where
      send : GroupHom B Stable
      send = π'∘∙Hom 27 f
      H : GroupHom B Stable
      H = compGroupHom (s (d · e)) send
      Q : GroupHom B C
      Q = compGroupHom (s e) q

      above : ImageBound h (fst Q)
      above = image-via (fst Q) (pos e ℤ[ C ]·_)
        (λ x → T.∣ fst q x , sym (homPresℤ· q x (pos e)) ∣₁) high

      below : ImageBound l (kernel-read H Q)
      below = image-via (kernel-read H Q) (fst (π'∘∙Hom 27 (f ∘∙ j)) ∘ (pos d ℤ[ A ]·_))
        (λ { (x , z) → T.map (λ { (y , p) → y , natural f (pos d ℤ[ A ]· y) ∙ cong (fst send) (homPresℤ· i y (pos d)
          ∙ cong (pos d ℤ[ B ]·_) p ∙ sym (multiply B x d e)) }) (exact (pos e ℤ[ B ]· x) z) })
        (low (f ∘∙ j))

Size : ℕ → ℕ → Type₀ → Type₀
Size d k A = Through d k (S A)

module Pair (n : ℕ) {A : Type₀} (a : S₊ (4 + n) → A) (b : S₊ (5 + n) → P.cofib a)
  (c : isConnected 4 A) where
  open Base.Pair n a b c hiding (carry)
  module Seq = Sequence i (π'∘∙Hom 27 E.j) E.kernel
  abstract
    carry : (d e l h : ℕ) → Size d l A → Small e h (π'Gr 27 Y) → Size (d · e) (h · l) B
    carry d e l h low high = Seq.combine d e l h low
      (move Y (compEquiv (quotient 13 f (pair a b)) (invEquiv (quotient 13 g (idEquiv _))))
        (isConnectedSubtr 2 3 (Old.bottom (13 + n) (up 13 g))) high (pt E.Y))
