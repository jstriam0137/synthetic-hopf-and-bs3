{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableRim where

-- In the James exact sequence a missed generator forces a nonzero
-- boundary. When the fibre group has bound two its inclusion is
-- therefore zero. This argument needs no decidability in that group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; inject<; toℕ-injective; fzero; fone; flast)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedFun≤)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound; Labels)
open import StemThree.BoundTransfers using (group-surjection-bound)
open import StemSeven.Residues using (reduce)
open import StemSeven.JamesDescent using (module Tiny)
import StemSeven.JamesBound as B

private
  module Count {A C : Group₀} (f : GroupHom A C) (m n : ℕ) (less : suc m < 2 + n)
    (e : GroupEquiv (ℤGroup/ (2 + n)) C) where
    gen = fst (fst e) (1 , tt)
    label : Fin (suc m) → Fin (2 + n)
    label = inject< less

    abstract
      missing : ImageBound m (fst f) → ¬ isInIm f gen
      missing size = T.rec Empty.isProp⊥ λ { (a , p) → rule a p }
        where
        rule : (a : fst A) → fst f a ≡ gen → Empty.⊥
        rule a p = T.rec Empty.isProp⊥ impossible (size (suc m) u)
          where
          u : Fin (suc m) → fst A
          u i = pos (fst i) ℤ[ A ]· a
          value : (i : Fin (suc m)) → fst (invEq (fst e) (fst f (u i))) ≡ fst i
          value i = cong (λ z → fst (invEq (fst e) z)) (homPresℤ· f a (pos (fst i))
              ∙ cong (pos (fst i) ℤ[ C ]·_) p
              ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (1 , tt) (pos (fst i))))
            ∙ cong fst (retEq (fst e) _) ∙ reduce (suc n) (1 , tt) (fst i)
            ∙ cong (_mod (2 + n)) (·-identityʳ (fst i))
            ∙ <→mod≡id (fst i) (2 + n) (<ᵗ→< {n = fst i} {m = 2 + n} (snd (label i)))
          impossible : Labels m (λ i → fst f (u i)) → Empty.⊥
          impossible (l , c) = let i , j , no , q = pigeonhole-special l in
            no (toℕ-injective {k = suc m}
              (sym (value i) ∙ cong (λ z → fst (invEq (fst e) z)) (c i j q) ∙ value j))

  module Small {A C : Group₀} (f : GroupHom A C) (size : Bound 2 (fst A)) where
    module G = GroupStr (snd A)
    abstract
      zero : (a : fst A) → ¬ (a ≡ G.1g) → isInKer f a → (x : fst A) → isInKer f x
      zero a nz p x = T.rec (GroupStr.is-set (snd C) _ _) (λ { (l , c) →
        choose (l , c) (Tiny.repeated (l fzero) (l fone) (l flast)) }) (size 3 family)
        where
        family : Fin 3 → fst A
        family (0 , _) = G.1g
        family (1 , _) = x
        family (2 , _) = a
        family (suc (suc (suc i)) , r) = Empty.rec r
        choose : ((l , c) : Labels 2 family) →
          ((l fzero ≡ l fone) ⊎ ((l fone ≡ l flast) ⊎ (l fzero ≡ l flast))) → isInKer f x
        choose (l , c) (inl r) = cong (fst f) (sym (c fzero fone r)) ∙ IsGroupHom.pres1 (snd f)
        choose (l , c) (inr (inl r)) = cong (fst f) (c fone flast r) ∙ p
        choose (l , c) (inr (inr r)) = Empty.rec (nz (sym (c fzero flast r)))

module Step (r k : ℕ) where
  open B.Reduction r k
  module D = M.InDegree k
  F = π'Gr k M.Q.fib
  low = suspMapπ'Hom {A = M.X} k
  inc = M.Q.fib→A k

  private
    abstract
      exact : suc (suc k) + 1 ≤ 3 · M.d → (x : π' (suc (suc (suc k))) M.Y)
        → ¬ isInIm suspension x → Bound 2 (fst F) → (y : fst F) → isInKer inc y
      exact conn x missed size y = T.rec (ST.squash₂ _ _) (λ { (v , p) →
        Small.zero inc size (fst boundary v)
          (λ q → missed (T.map (λ { (a , e) → a , sym (R.realize-bottom a)
            ∙ cong (fst R.realize) e ∙ p }) (M.Q.Ker-B→fib⊂Im-A→B k v q)))
          (M.Q.Im-B→fib⊂Ker-fib→A k _ T.∣ v , refl ∣₁) y }) (R.onto conn x)

      descend : suc k + 2 ≤ 3 · M.d → ((y : fst F) → isInKer inc y) → isInjective low
      descend conn kill x p = T.rec (ST.squash₂ _ _) (λ { (y , q) → sym q ∙ kill y })
        (M.Q.Ker-A→B⊂Im-fib→A k x (sym (retEq (fst e) _)
          ∙ cong (invEq (fst e)) (D.realize-bottom x ∙ p ∙ sym (IsGroupHom.pres1 (snd D.realize)))
          ∙ retEq (fst e) _))
        where
        e : GroupEquiv (π'Gr k M.stage) (π'Gr (suc k) M.Y)
        e = D.equiv conn

  abstract
    injective : (m n : ℕ) → suc m < 2 + n → suc k + 2 ≤ 3 · M.d → suc k + 1 ≤ M.t →
      Bound 2 (π' (suc k) (S₊∙ M.s)) → GroupEquiv (ℤGroup/ (2 + n)) (π'Gr (suc (suc k)) M.Y)
      → ImageBound m (fst suspension) → isInjective low
    injective m n less conn rim upper e size = descend conn
      (exact (subst (_≤ 3 · M.d) (cong suc (+-suc k 1)) conn)
        (fst (fst e) (1 , tt)) (Count.missing suspension m n less e size)
        (group-surjection-bound (π'∘∙Hom k M.rim)
          (post-surjective k M.rim (isConnectedFun≤ _ _ _ rim M.rim-connected)) upper))
