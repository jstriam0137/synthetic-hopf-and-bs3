{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Cyclic120 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm; ·-assoc; ·-identityʳ; inj-sm·; snotz)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient; zero-charac-gen; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int using (pos; pos·pos)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import StemThree.FiniteFamilyBound using (Bound)

-- Work with the projection ℤ → ℤ/N → B. The chart need not send
-- one to the distinguished boundary class.
module Chart (k : ℕ) (B : Group₀) (e : GroupEquiv (ℤGroup/ suc k) B) where
  private
    N = suc k
    module B = GroupStr (snd B)
    f = fst (fst e)
    index = invEq (fst e)
    sec = secEq (fst e)
    unit = IsGroupHom.pres1 (snd e)
    proj : GroupHom ℤGroup B
    proj = compGroupHom (ℤ→Fin k , isHomℤ→Fin k) (GroupEquiv→GroupHom e)
    point : ℕ → fst B
    point i = fst proj (pos i)

    abstract
      multiple : (n i : ℕ) → pos n ℤ[ B ]· point i ≡ point (n · i)
      multiple n i = sym (homPresℤ· proj (pos i) (pos n))
        ∙ cong (fst proj) (sym (ℤ·≡· (pos n) (pos i)) ∙ sym (pos·pos n i))

      represents : (x : fst B) → point (fst (index x)) ≡ x
      represents x = cong f (toℕ-injective {k = N}
        (<→mod≡id _ N (<ᵗ→< {n = fst (index x)} {m = N} (snd (index x))))) ∙ sec x

      residue : (i : ℕ) → point i ≡ B.1g → i mod N ≡ 0
      residue i h = cong fst (sym (retEq (fst e) (ℤ→Fin k (pos i)))
        ∙ cong index (h ∙ sym unit) ∙ retEq (fst e) (0 , tt))

  bound : Bound N (fst B)
  bound n g = PT.∣ (λ i → index (g i)) ,
    (λ i j p → sym (sec (g i)) ∙ cong f p ∙ sec (g j)) ∣₁

  generator : fst B
  generator = point 1

  abstract
    generates : (x : fst B) → pos (fst (index x)) ℤ[ B ]· generator ≡ x
    generates x = multiple (fst (index x)) 1 ∙ cong point (·-identityʳ (fst (index x))) ∙ represents x

    detect : (n : ℕ) → pos n ℤ[ B ]· generator ≡ B.1g → n mod N ≡ 0
    detect n p = residue n (cong point (sym (·-identityʳ n)) ∙ sym (multiple n 1) ∙ p)

    period : (x : fst B) → pos N ℤ[ B ]· x ≡ B.1g
    period x = cong (pos N ℤ[ B ]·_) (sym (represents x)) ∙ multiple N (fst (index x))
      ∙ cong f (toℕ-injective {k = N}
          (cong (_mod N) (·-comm N (fst (index x))) ∙ zero-charac-gen N (fst (index x)))) ∙ unit

  -- In order N = n · m, every class killed by n is an m-fold multiple.
  -- If i represents x, then n · i = N · q. Cancel n before projecting q.
  divide : (a m : ℕ) → suc a · m ≡ N → (x : fst B) → pos (suc a) ℤ[ B ]· x ≡ B.1g
    → Σ[ z ∈ fst B ] pos m ℤ[ B ]· z ≡ x
  divide a m factor x h = point q , multiple m q ∙ cong point cancel ∙ represents x
    where
    n = suc a
    i = fst (index x)
    q = quotient (n · i) / N
    vanishes : (n · i) mod N ≡ 0
    vanishes = residue (n · i) (sym (multiple n i) ∙ cong (pos n ℤ[ B ]·_) (represents x) ∙ h)
    cancel : m · q ≡ i
    cancel = inj-sm· {m = a} {l = m · q} {n = i}
      (·-assoc n m q ∙ cong (_· q) factor ∙ cong (_+ N · q) (sym vanishes) ∙ ≡remainder+quotient N (n · i))

module From (B : Group₀) (eq : GroupEquiv (ℤGroup/ 120) B) where
  private
    module C = Chart 119 B eq
    module B = GroupStr (snd B)
  open C public using (bound; period)

  third : pos 40 ℤ[ B ]· fst (fst eq) (1 , tt) ≡ B.1g → Empty.⊥
  third p = snotz (C.detect 40 p)

  fifth : pos 24 ℤ[ B ]· fst (fst eq) (1 , tt) ≡ B.1g → Empty.⊥
  fifth p = snotz (C.detect 24 p)

  half : (d : fst B) → pos 60 ℤ[ B ]· d ≡ B.1g
    → Σ[ z ∈ fst B ] pos 2 ℤ[ B ]· z ≡ d
  half = C.divide 59 2 refl
