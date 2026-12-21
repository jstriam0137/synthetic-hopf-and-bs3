{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ScaledExcision where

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

-- If the d-multiples below and e-multiples above are small,
-- the d·e-multiples in the extension are small. This also applies
-- to an exact sequence with noninjective left map.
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

Small : ℕ → ℕ → Group₀ → Type₀
Small d n G = ImageBound n (pos d ℤ[ G ]·_)

trivial : {n : ℕ} (G : Group₀) → Bound n (fst G) → Small 1 n G
trivial G = source-bound (pos 1 ℤ[ G ]·_)

module Sequence {A B C : Group₀} (comm : Comm B) (i : GroupHom A B) (q : GroupHom B C)
    (exact : (x : fst B) → isInKer q x → isInIm i x) where
  abstract
    combine : (d e l h : ℕ) → Small d l A → Small e h C → Small (d · e) (h · l) B
    combine d e l h low high = extension H Q above below
      where
      H : GroupHom B B
      H = Torsion.scale B comm (d · e)
      Q : GroupHom B C
      Q = compGroupHom (Torsion.scale B comm e) q

      above : ImageBound h (fst Q)
      above = image-via (fst Q) (pos e ℤ[ C ]·_)
        (λ x → T.∣ fst q x , sym (homPresℤ· q x (pos e)) ∣₁) high

      below : ImageBound l (kernel-read H Q)
      below = image-via (kernel-read H Q) (fst i ∘ (pos d ℤ[ A ]·_))
        (λ { (x , z) → T.map (λ { (y , p) → y , homPresℤ· i y (pos d)
          ∙ cong (pos d ℤ[ B ]·_) p ∙ sym (multiply B x d e) }) (exact (pos e ℤ[ B ]· x) z) })
        (image-postcompose (pos d ℤ[ A ]·_) (fst i) low)

Size : ℕ → ℕ → Type₀ → Type₀
Size d k A = Small d k (π'Gr 27 (S A))

abstract
  move : {d k : ℕ} {A : Type₀} (Y : Pointed₀) → A ≃ typ Y → isConnected 2 (typ Y) →
    Small d k (π'Gr 27 Y) → (a : A) → Small d k (π'Gr 27 (A , a))
  move {d} {k} Y e c p = subst (λ X → (x : X) → Small d k (π'Gr 27 (X , x))) (sym (ua e))
    (λ y → Tr.rec (isPropImageBound k (pos d ℤ[ π'Gr 27 (typ Y , y) ]·_)) (λ q → subst (λ z → Small d k (π'Gr 27 (typ Y , z))) q p)
      (fst (isConnectedPath 1 c (pt Y) y)))

module Pair (n : ℕ) {A : Type₀} (a : S₊ (4 + n) → A) (b : S₊ (5 + n) → P.cofib a)
  (c : isConnected 4 A) where
  open Base.Pair n a b c hiding (carry)
  module Seq = Sequence (π'-comm 26 {A = S B}) (π'∘∙Hom 27 i) (π'∘∙Hom 27 E.j) E.kernel
  abstract
    carry : (d e l h : ℕ) → Size d l A → Small e h (π'Gr 27 Y) → Size (d · e) (h · l) B
    carry d e l h low high = Seq.combine d e l h low
      (move Y (compEquiv (quotient 13 f (pair a b)) (invEquiv (quotient 13 g (idEquiv _))))
        (isConnectedSubtr 2 3 (Old.bottom (13 + n) (up 13 g))) high (pt E.Y))
