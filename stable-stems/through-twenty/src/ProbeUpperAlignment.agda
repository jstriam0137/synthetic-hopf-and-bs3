{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeUpperAlignment where

-- Compare the two sets of tracks on the same base. Retain the five
-- low tracks and the separate square-four track. The four others
-- differ pointwise by a loop in a product of four EM spaces.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (symDistr; assoc; lUnit; lCancel; rCancel)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMProduct)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop-equivalence)
open import TwentyRelativeDomain using (P; coordinates; K)
open import SteenrodChains using (shift)

L = EMProduct (coordinates P)
d : Fin 10 → ℕ
d i = 42 + shift P (fst i)

Low : Fin 10 → Type
Low (5 , _) = ⊥
Low (6 , _) = ⊥
Low (7 , _) = ⊥
Low (8 , _) = ⊥
Low _ = Unit

private
  abstract
    turns : {A : Type} {x y t : A} (a b : x ≡ t) (u : y ≡ t)
      → a ∙ (sym u ∙ sym ((sym b ∙ a) ∙ sym u)) ≡ b
    turns a b u =
      cong (a ∙_) (cong (sym u ∙_) (symDistr (sym b ∙ a) (sym u))
        ∙ assoc (sym u) u (sym (sym b ∙ a))
        ∙ cong (_∙ sym (sym b ∙ a)) (lCancel u)
        ∙ sym (lUnit _) ∙ symDistr (sym b) a)
      ∙ assoc a (sym a) b ∙ cong (_∙ b) (rCancel a) ∙ sym (lUnit _)

    compare : {A : I → Type} {x z : A i0} {y : A i1}
      → PathP A x y → PathP A z y → x ≡ z
    compare {A} p q = sym (fromPathP {A = λ i → A (~ i)} (symP p))
      ∙ fromPathP {A = λ i → A (~ i)} (symP q)

module Axis (n : ℕ) where
  abstract
    choose : (pt (K (suc n)) ≡ pt (K (suc n))) → typ (K n)
    choose l = invEq (cup-loop-equivalence n) l

    realizes : (l : pt (K (suc n)) ≡ pt (K (suc n))) → cup-loop n (choose l) ≡ l
    realizes l = secEq (cup-loop-equivalence n) l

module On {B : Pointed₀} (q : B →∙ L) where
  Y = fiber∙ q
  track : typ B → Type
  track b = fst q b ≡ pt L
  slice : (i : Fin 10) (b : typ B) → Type
  slice i b = fst q b i ≡ pt L i
  part : (y : typ Y) (i : Fin 10) → slice i (fst y)
  part y i k = snd y k i
  Aligned : typ Y → typ Y → Type
  Aligned y y′ = Σ[ p ∈ fst y ≡ fst y′ ] ((i : Fin 10) → Low i →
    PathP (λ t → slice i (p t)) (part y i) (part y′ i))

  module Compare (Keep : Fin 10 → Type) (y y′ : typ Y)
      (s : Σ[ p ∈ fst y ≡ fst y′ ] ((i : Fin 10) → Keep i →
        PathP (λ t → slice i (p t)) (part y i) (part y′ i))) where
    private
      p = fst s
      b = subst track (sym p) (snd y′)
      square : PathP (λ t → track (p t)) b (snd y′)
      square = symP (subst-filler track (sym p) (snd y′))
      change : pt L ≡ pt L
      change = sym b ∙ snd y

    turn : (i : Fin 10) → typ (K (d i))
    turn i = Axis.choose (d i) (λ k → change k i)
    abstract
      reads : (i : Fin 10) → cup-loop (d i) (turn i) ≡ (λ k → change k i)
      reads i = Axis.realizes (d i) (λ k → change k i)
      quiet : (i : Fin 10) → Keep i → refl ≡ (λ k → change k i)
      quiet i t = sym (cong (sym (λ k → b k i) ∙_)
         (compare {A = λ z → slice i (p z)} (snd s i t) (λ z k → square z k i))
         ∙ lCancel _)

      whole : (l : pt L ≡ pt L)
        → ((i : Fin 10) → _≡_ {A = pt L i ≡ pt L i} (λ k → l k i) (λ k → change k i))
        → l ≡ change
      whole l h j k i = h i j k
      shift-path : (l : pt L ≡ pt L)
        → ((i : Fin 10) → _≡_ {A = pt L i ≡ pt L i} (λ k → l k i) (λ k → change k i))
        → _≡_ {A = typ Y} (fst y , snd y ∙ (sym (snd q) ∙ sym (l ∙ sym (snd q)))) y′
      shift-path l h = ΣPathP (p ,
        (cong (λ e → snd y ∙ (sym (snd q) ∙ sym (e ∙ sym (snd q)))) (whole l h)
        ∙ turns (snd y) b (snd q)) ◁ square)

  module At (y y′ : typ Y) (s : Aligned y y′) = Compare Low y y′ s

  module For {U : Pointed₀} (g g′ : U →∙ Y) (p : (x : typ U) → Aligned (fst g x) (fst g′ x)) where
    module A (x : typ U) = At (fst g x) (fst g′ x) (p x)
    Root : (i : Fin 10) → Type
    Root i = A.turn (pt U) i ≡ pt (K (d i))
    Pick = Root (5 , tt) × Root (6 , tt) × Root (7 , tt) × Root (8 , tt)
    private
      abstract
        root : (i : Fin 10) → isConnected 2 (typ (K (d i))) → T.∥ Root i ∥₁
        root i c = Tr.rec {n = 1} T.squash₁ (λ a → T.∣ a ∣₁)
          (fst (isConnectedPath 1 c (A.turn (pt U) i) (pt (K (d i)))))
    abstract
      exists : T.∥ Pick ∥₁
      exists = T.map2 _,_ (root (5 , tt) (isConnectedSubtr 2 61 (isConnectedEM 62))) (T.map2 _,_ (root (6 , tt) (isConnectedSubtr 2 59 (isConnectedEM 60)))
        (T.map2 _,_ (root (7 , tt) (isConnectedSubtr 2 61 (isConnectedEM 62))) (root (8 , tt) (isConnectedSubtr 2 62 (isConnectedEM 63)))))
