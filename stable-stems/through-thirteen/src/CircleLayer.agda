{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleLayer where
import CirclePairBounds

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

-- In this range each pair of cells can be estimated separately.
-- Multiplying two finite-family bounds needs neither decidable
-- equality nor a choice of representatives for an infinite family.
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
import Cubical.HITs.Truncation as Tr
open import StemSeven.PairCollapse using (inc; collapse; pair)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
import FibreConeExcision
import LongMoorePairs as Old

S : Type₀ → Pointed₀
S A = Susp∙ (Susp^' 12 A)

Size : ℕ → Type₀ → Type₀
Size k A = Bound k (π' 28 (S A))

abstract
  move : {k : ℕ} {A : Type₀} (Y : Pointed₀) → A ≃ typ Y → isConnected 2 (typ Y) →
    Bound k (π' 28 Y) → (a : A) → Bound k (π' 28 (A , a))
  move {k} Y e c p = subst (λ X → (x : X) → Bound k (π' 28 (X , x))) (sym (ua e))
    (λ y → Tr.rec (isPropBound _ _) (λ q → subst (λ z → Bound k (π' 28 (typ Y , z))) q p)
      (fst (isConnectedPath 1 c (pt Y) y)))

  first : (u : S₊ 3 → S₊ 3) → isConnected 4 (P.cofib u)
  first u = isConnectedCofib 2 {f = u} (isConnectedFunCancel' u (λ _ → tt) 3
    (isConnected→isConnectedFun 4 (sphereConnected 3))
    (isConnected→isConnectedFun 3 (isConnectedSubtr 3 1 (sphereConnected 3))))

  initial : (u : S₊ 3 → S₊ 3) → Bound 2 (π' 28 (P.cofib∙ (up 13 u))) → Size 2 (P.cofib u)
  initial u h = move (P.cofib∙ (up 13 u)) (invEquiv (quotient 13 u (idEquiv _)))
    (isConnectedSubtr 2 3 (Old.bottom 11 (up 13 u))) h (pt (S (P.cofib u)))

module Pair (n : ℕ) {A : Type₀} (a : S₊ (4 + n) → A) (b : S₊ (5 + n) → P.cofib a)
  (c : isConnected 4 A) where
  B = P.cofib b
  f = inc b ∘ inc a
  g = collapse ∘ b
  Y = P.cofib∙ (up 13 g)
  i : S A →∙ S B
  i = up 13 f , refl

  abstract
    connected : isConnectedFun 5 f
    connected = isConnectedComp _ _ 5
      (inrConnected 5 (λ _ → tt) b (isConnected→isConnectedFun 5
        (isConnectedSubtr' (suc n) 5 (sphereConnected (5 + n)))))
      (inrConnected 5 (λ _ → tt) a (isConnected→isConnectedFun 5
        (isConnectedSubtr' n 5 (sphereConnected (4 + n)))))

    next : isConnected 4 B
    next = isConnectedFun→isConnected 4 (isConnectedFunCancel f (λ _ → tt) 3
      (isConnectedFunSubtr 3 2 _ connected) (isConnected→isConnectedFun 4 c))

  module E = FibreConeExcision.Attachment 27 16 13 refl (c-up 13 4 c) i
    (isConnectedFunSubtr 14 4 _ (cf-up 13 5 f connected))

  abstract
    carry : (l h : ℕ) → Size l A → Bound h (π' 28 Y) → Size (h · l) B
    carry l h low high = extension-from-lift idGroupHom (π'∘∙Hom 27 E.j) (fst (π'∘∙Hom 27 i))
      (λ _ t → target _ (fst (π'∘∙Hom 27 E.j) ∘ t))
      E.kernel (source-bound (fst (π'∘∙Hom 27 i)) low)
      where
      target : Bound h (π' 28 E.Y)
      target = move Y (compEquiv (quotient 13 f (pair a b)) (invEquiv (quotient 13 g (idEquiv _))))
        (isConnectedSubtr 2 3 (Old.bottom (13 + n) (up 13 g))) high (pt E.Y)
