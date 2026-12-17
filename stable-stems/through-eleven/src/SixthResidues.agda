{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthResidues where

-- In C₂₄ × C₂ a lift of the first stable direction has odd
-- first coordinate. Its double generates the part of the stable
-- kernel left after multiplication by three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open IsGroupHom

C = ℤGroup/ 24
D = DirProd C (ℤGroup/ 2)
module M = GroupStr (snd C)
module U = GroupStr (snd D)
ε : fst D
ε = (0 , tt) , (1 , tt)
g : fst D
g = (1 , tt) , (0 , tt)
r : fst D
r = (6 , tt) , (0 , tt)

private
  ≡-× : {x y : fst D} → (fst x ≡ fst y) × (snd x ≡ snd y) → x ≡ y
  ≡-× (p , q) i = p i , q i
  data Case (i : Fin 24) : Type₀ where
    double : (a : Fin 24) (k : ℕ) → i ≡ a M.· a →
      pos 3 ℤ[ D ]· (i , (0 , tt)) ≡ pos k ℤ[ D ]· r → Case i
    single : (a : Fin 24) (k : ℕ) → i ≡ (1 , tt) M.· (a M.· a) →
      ((j : Fin 2) → r ≡ pos k ℤ[ D ]· (pos 2 ℤ[ D ]· (i , j))) → Case i

  classify : (i : Fin 24) → Case i
  classify (0 , _) = double (0 , tt) 0 refl refl
  classify (1 , _) = single (0 , tt) 3 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (2 , _) = double (1 , tt) 1 refl refl
  classify (3 , _) = single (1 , tt) 9 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (4 , _) = double (2 , tt) 2 refl refl
  classify (5 , _) = single (2 , tt) 3 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (6 , _) = double (3 , tt) 3 refl refl
  classify (7 , _) = single (3 , tt) 9 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (8 , _) = double (4 , tt) 0 refl refl
  classify (9 , _) = single (4 , tt) 3 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (10 , _) = double (5 , tt) 1 refl refl
  classify (11 , _) = single (5 , tt) 9 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (12 , _) = double (6 , tt) 2 refl refl
  classify (13 , _) = single (6 , tt) 3 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (14 , _) = double (7 , tt) 3 refl refl
  classify (15 , _) = single (7 , tt) 9 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (16 , _) = double (8 , tt) 0 refl refl
  classify (17 , _) = single (8 , tt) 3 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (18 , _) = double (9 , tt) 1 refl refl
  classify (19 , _) = single (9 , tt) 9 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (20 , _) = double (10 , tt) 2 refl refl
  classify (suc (20) , _) = single (10 , tt) 3 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (suc (suc (20)) , _) = double (11 , tt) 3 refl refl
  classify (suc (suc (suc (20))) , _) = single (11 , tt) 9 refl λ { (0 , _) → refl ; (1 , _) → refl ; (2 , ()) }
  classify (suc (suc (suc (suc (20)))) , ())

module Read {Y : Group₀} (s : GroupHom D Y)
            (two : (y : fst Y) → pos 2 ℤ[ Y ]· y ≡ GroupStr.1g (snd Y))
            (nonzero : ¬ isInKer s ε) where
  private
    module A = GroupStr (snd Y)
    e = fst s ε
    h = fst s g
    tail : Fin 2 → fst Y
    tail j = fst s ((0 , tt) , j)
    twice : (x : fst Y) → x A.· x ≡ A.1g
    twice x = cong (x A.·_) (sym (A.·IdR x)) ∙ two x
    clean : (a : Fin 24) (j : Fin 2) → fst s (a M.· a , j) ≡ tail j
    clean a j =
      let x : fst D
          x = a , (0 , tt)
          y : fst D
          y = (0 , tt) , j
      in cong (fst s) (sym (≡-× (M.·IdR (a M.· a) , GroupStr.·IdL (snd (ℤGroup/ 2)) j)))
        ∙ pres· (snd s) (x U.· x) y ∙ cong (A._· tail j) (pres· (snd s) x x ∙ twice _) ∙ A.·IdL _
    shift : (a : Fin 24) (j : Fin 2) → fst s ((1 , tt) M.· (a M.· a) , j) ≡ h A.· tail j
    shift a j = cong (fst s) (≡-× (refl , sym (GroupStr.·IdL (snd (ℤGroup/ 2)) j)))
      ∙ pres· (snd s) g (a M.· a , j) ∙ cong (h A.·_) (clean a j)
    unit : tail (0 , tt) ≡ A.1g
    unit = pres1 (snd s)

  module With (u : fst D) (nz : ¬ isInKer s u) (ne : ¬ (fst s u ≡ e)) where
    private
      bad : (j : Fin 2) → fst s u ≡ tail j → ⊥
      bad (0 , _) q = nz (q ∙ unit)
      bad (1 , _) q = ne q
      bad (2 , ())
      away : (i j : Fin 2) → h A.· tail j ≡ A.1g → h A.· tail i ≡ fst s u → ⊥
      away (0 , _) j q p = bad j (sym p ∙ cong (h A.·_) unit
        ∙ cong (h A.·_) (sym (twice (tail j))) ∙ A.·Assoc h _ _
        ∙ cong (A._· tail j) q ∙ A.·IdL _)
      away (1 , _) (0 , _) q p = ne (sym p ∙ cong (A._· e)
        (sym (A.·IdR h) ∙ cong (h A.·_) (sym unit) ∙ q) ∙ A.·IdL _)
      away (1 , _) (1 , _) q p = nz (sym p ∙ q)
      away (1 , _) (2 , ()) q p
      away (2 , ()) j q p

      no : (j : Fin 2) → h A.· tail j ≡ A.1g → ⊥
      no j q = reject (fst u) (snd u) refl
        where
        reject : (a : Fin 24) (b : Fin 2) → (a , b) ≡ u → ⊥
        reject i b t with classify i
        ... | double a k p _ = bad b (cong (fst s) (sym t ∙ ≡-× (p , refl)) ∙ clean a b)
        ... | single a k p _ = away b j q (sym (shift a b) ∙ cong (fst s) (≡-× (sym p , refl) ∙ t))

    abstract
      direction : Σ[ k ∈ ℕ ] r ≡ pos k ℤ[ D ]· (pos 2 ℤ[ D ]· u)
      direction with classify (fst u)
      ... | double a k p _ = Empty.rec (bad (snd u) (cong (fst s) (≡-× (p , refl)) ∙ clean a (snd u)))
      ... | single a k p q = k , q (snd u)
      kernel : (x : fst D) → isInKer s x → Σ[ k ∈ ℕ ] pos 3 ℤ[ D ]· x ≡ pos k ℤ[ D ]· r
      kernel (i , j) z with classify i
      ... | single a k p _ = Empty.rec (no j (sym (shift a j) ∙ cong (fst s) (≡-× (sym p , refl)) ∙ z))
      ... | double a k p q with j
      ...    | (0 , _) = k , q
      ...    | (1 , _) = Empty.rec (nonzero (sym (clean a (1 , tt))
          ∙ cong (fst s) (≡-× (sym p , refl)) ∙ z))
      ...    | (2 , ())

module Cover {X Y : Group₀} (d : GroupEquiv D X) (s : GroupHom X Y)
             (two : (y : fst Y) → pos 2 ℤ[ Y ]· y ≡ GroupStr.1g (snd Y))
             (eps : ¬ isInKer s (fst (fst d) ε)) where
  private
    e = GroupEquiv→GroupHom d
    π = invEq (fst d)
    module V = Read (compGroupHom e s) two eps

  module At (u : fst X) (nz : ¬ isInKer s u)
            (ne : ¬ (fst s u ≡ fst s (fst e ε))) where
    private
      module L = V.With (π u) (λ p → nz (cong (fst s) (sym (secEq (fst d) u)) ∙ p))
        (λ p → ne (cong (fst s) (sym (secEq (fst d) u)) ∙ p))
      k = fst L.direction

      abstract
        step : fst e r ≡ pos k ℤ[ X ]· (pos 2 ℤ[ X ]· u)
        step = cong (fst e) (snd L.direction)
          ∙ homPresℤ· e (pos 2 ℤ[ D ]· π u) (pos k)
          ∙ cong (pos k ℤ[ X ]·_) (homPresℤ· e (π u) (pos 2)
            ∙ cong (pos 2 ℤ[ X ]·_) (secEq (fst d) u))

    module Map {B C : Group₀} (f : GroupHom X B) (j : GroupHom C B)
               (b : fst C) (shuffle : pos 2 ℤ[ B ]· fst f u ≡ fst j b) where
      private
        h = compGroupHom e f
        c = pos k ℤ[ C ]· b
        abstract
          first : fst h r ≡ fst j c
          first = cong (fst f) step ∙ homPresℤ· f (pos 2 ℤ[ X ]· u) (pos k)
            ∙ cong (pos k ℤ[ B ]·_) (homPresℤ· f u (pos 2) ∙ shuffle)
            ∙ sym (homPresℤ· j b (pos k))

      abstract
        factor : (x : fst X) → isInKer s x → Σ[ v ∈ fst C ] pos 3 ℤ[ B ]· fst f x ≡ fst j v
        factor x p =
          let n , t = L.kernel (π x) (cong (fst s) (secEq (fst d) x) ∙ p)
          in pos n ℤ[ C ]· c ,
            cong (pos 3 ℤ[ B ]·_) (cong (fst f) (sym (secEq (fst d) x)))
            ∙ sym (homPresℤ· h (π x) (pos 3)) ∙ cong (fst h) t
            ∙ homPresℤ· h r (pos n) ∙ cong (pos n ℤ[ B ]·_) first
            ∙ sym (homPresℤ· j c (pos n))
