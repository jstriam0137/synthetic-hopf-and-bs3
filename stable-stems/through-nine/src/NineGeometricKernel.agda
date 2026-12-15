{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineGeometricKernel where

-- The suspension of the nonzero class of π₁₁(S²) and any James lift
-- of the order-two class in π₁₂(S⁵) give four distinct elements.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq; _≃_)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero≠fone)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; isInKer; isMono; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import LowClassification using (eleven-two)
open import NineGeometric using (A; U; adj; target; nonzero)
import NineGeometric as Geo
import NineGeometricLift as Higher
import StemSeven.RimRunJames as Pairs
import NineJamesHalves as Halves
import JamesTest
import JamesFibreComparison as J

B = π'Gr 10 (S₊∙ 2)
E : GroupHom B A
E = suspMapπ'Hom 10

b : fst A
b = fst E (fst (fst eleven-two) (1 , tt))

open IsGroupHom

abstract
  twice : pos 2 ℤ[ A ]· b ≡ 1π' 12
  twice = sym (homPresℤ· E (fst (fst eleven-two) (1 , tt)) (pos 2))
    ∙ cong (fst E) (Chart.period 1 B eleven-two _) ∙ pres1 (snd E)

-- This set-theoretic lower bound does not assume either lift has order two.
module Four {X Y : Group₀} (f : GroupHom X Y)
  (x : fst X) (nz : ¬ (fst f x ≡ GroupStr.1g (snd Y)))
  (w : Fin 2 → fst X)
  (mono : (i j : Fin 2) → w i ≡ w j → i ≡ j)
  (zero : (i : Fin 2) → isInKer f (w i)) where
  module M = GroupStr (snd X)
  module N = GroupStr (snd Y)
  pick : Fin 2 → fst X
  pick (0 , _) = M.1g
  pick (1 , _) = x
  pick (suc (suc _) , r) = Empty.rec r

  distinct : (i j : Fin 2) → fst f (pick i) ≡ fst f (pick j) → i ≡ j
  distinct (0 , _) (0 , _) r = refl
  distinct (1 , _) (1 , _) r = refl
  distinct (0 , _) (1 , _) r = Empty.rec (nz (sym r ∙ pres1 (snd f)))
  distinct (1 , _) (0 , _) r = Empty.rec (nz (r ∙ pres1 (snd f)))
  distinct (suc (suc _) , e) j r = Empty.rec e
  distinct i (suc (suc _) , e) r = Empty.rec e

  send : Fin 2 × Fin 2 → fst X
  send (i , j) = pick i M.· w j
  image : (i j : Fin 2) → fst f (send (i , j)) ≡ fst f (pick i)
  image i j = pres· (snd f) (pick i) (w j) ∙ cong (fst f (pick i) N.·_) (zero j) ∙ N.·IdR _
  cancel : (i j : Fin 2 × Fin 2) → send i ≡ send j → i ≡ j
  cancel (i , u) (j , v) r = ≡-× e (mono u v (GroupTheory.·CancelL X (pick i)
    (r ∙ cong (λ z → pick z M.· w v) (sym e))))
    where e = distinct i j (sym (image i u) ∙ cong (fst f) r ∙ image j v)

  code = Iso-Fin×Fin-Fin· {2} {2}
  embedding : Fin 4 ↪ fst X
  embedding = send ∘ Iso.inv code , injEmbedding M.is-set
    (λ {i} {j} r → sym (Iso.sec code i)
      ∙ cong (Iso.fun code) (cancel (Iso.inv code i) (Iso.inv code j) r) ∙ Iso.sec code j)

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module F = Higher.On.F h p
  module G = J.On.G h p
  open Geo.On h p using (H; realizes)
  private
    j = G.A→B 10
    q = F.fib→A 10
    loop = fst (adj 10 1)

  abstract
    triangle : (z : fst B) → Iso.fun loop (fst E z) ≡ fst q (fst j z)
    triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong (Iso.fun loop) (cong S.∣_∣₂ (bot□ {A = S₊∙ 2} 10 u))
          ∙ Iso.sec loop _ ∙ cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)

    faithful : isInjective j → isInjective E
    faithful mono x r = mono x (Higher.On.faithful h p _ (sym (triangle x)
      ∙ cong (Iso.fun loop) r ∙ pres1 (snd (adj 10 1))))

    killed : (x : fst B) → isInKer H (fst E x)
    killed x = cong (Iso.inv (fst (adj 10 3))) (cong (fst (F.A→B 10)) (triangle x)
      ∙ F.Im-fib→A⊂Ker-A→B 10 _ T.∣ fst j x , refl ∣₁)
      ∙ pres1 (snd (invGroupIso (adj 10 3)))
      where open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso)

    survives : isInjective j → ¬ (b ≡ 1π' 12)
    survives mono r = fzero≠fone {k = 0} (sym (retEq e (0 , tt))
      ∙ cong (invEq e) (pres1 (snd eleven-two) ∙ sym (faithful mono _ r)) ∙ retEq e (1 , tt))
      where
      e : Fin 2 ≃ fst B
      e = fst eleven-two

    lower : isInjective j → T.∥ Fin 4 ↪ fst A ∥₁
    lower mono = T.map (λ { (x , e) →
      Four.embedding H x (λ r → nonzero (sym e ∙ r))
        (fst E ∘ fst c) distinct (λ i → killed (fst c i)) }) realizes
      where
      c : Fin 2 ≃ fst B
      c = fst eleven-two
      distinct : (i j : Fin 2) → fst E (fst c i) ≡ fst E (fst c j) → i ≡ j
      distinct i j r = sym (retEq c i) ∙ cong (invEq c)
        (isInjective→isMono E (faithful mono) {fst c i} {fst c j} r) ∙ retEq c j

-- These statements require no choice of James map.
abstract
  faithful : isInjective E
  faithful x e = T.rec (S.squash₂ _ _) (λ { (h , p) →
    On.faithful h p (Halves.On.injective₁₁ h p) x e }) Pairs.extension

  survives : ¬ (b ≡ 1π' 12)
  survives = T.rec (isProp¬ _) (λ { (h , p) →
    On.survives h p (Halves.On.injective₁₁ h p) }) Pairs.extension

  lower : T.∥ Fin 4 ↪ fst A ∥₁
  lower = T.rec T.squash₁ (λ { (h , p) →
    On.lower h p (Halves.On.injective₁₁ h p) }) Pairs.extension
