{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.StableCandidate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.StableSplit using (Period)
import StemSeven.TorsionTransfer as TT

private
  module ConsecutivePowers where
    -- A single element with 240 distinct consecutive multiples.
    -- The coefficient 225 kills both odd components and is 1 modulo 16.
    open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm; ·-identityˡ; ·-identityʳ; _≡ᵇ_; ≡→≡ᵇ)
    open import Cubical.Data.Nat.Mod using (_mod_; mod-idempotent; mod·mod≡mod)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Bool.Base using (Bool; false; not; Bool→Type)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Empty using (⊥)
    open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.FifteenIndex using (module Order15)
    open import StemSeven.Residues using (reduce; each)
    import StemSeven.Divisibility as D
    import StemThree.CyclicPower as CP

    private
      total : ℕ → ℕ
      total n = (n mod 16) + (n mod 15)
      valid : ℕ → Bool
      valid i = not (total (suc i) ≡ᵇ 0)
      contradiction : (b : Bool) → Bool→Type (not b) → Bool→Type b → ⊥
      contradiction false _ p = p
      abstract
        separate : (i : Fin 239) → total (suc (fst i)) ≡ 0 → ⊥
        separate i p = contradiction (total (suc (fst i)) ≡ᵇ 0) (each 239 valid tt i) (≡→≡ᵇ p)

    module On (A : Group₀) (comm : TT.Comm A) (period : Period A 737280)
      (x : fst A) (det : D.On.Detects A x 16)
      (y : fst A) (p : pos 15 ℤ[ A ]· y ≡ GroupStr.1g (snd A))
      (three : ¬ pos 5 ℤ[ A ]· y ≡ GroupStr.1g (snd A))
      (five : ¬ pos 3 ℤ[ A ]· y ≡ GroupStr.1g (snd A)) where
      private
        module H = GroupStr (snd A)
        module L = TT.Torsion A comm
        module M = Order15 A y p three five
        module N = CP.Generated A y 14 p
        act : ℕ → fst A → fst A
        act n = pos n ℤ[ A ]·_
        b = act 225 x

      candidate = b H.· y
      module Test = D.On A candidate

      private
        abstract
          pure : act 16384 b ≡ H.1g
          pure = sym (multiply A x 16384 225) ∙ multiply A x 5 737280
            ∙ cong (act 5) (period x) ∙ rUnitℤ· A (pos 5)

          odd : (n : ℕ) → act n candidate ≡ H.1g → act n y ≡ H.1g
          odd n e = sym (snd (TT.inverse 15 16384 4 4369 refl) A (act n y)
            (homPresℤ· (L.scale 15) y (pos n) ∙ cong (act n) p ∙ rUnitℤ· A (pos n)))
            ∙ cong (act 4) (homPresℤ· (L.scale 16384) y (pos n)
              ∙ cong (act n) (sym (IsGroupHom.pres· (snd (L.scale 16384)) b y
                ∙ cong (H._· act 16384 y) pure ∙ H.·IdL _))
              ∙ sym (homPresℤ· (L.scale 16384) candidate (pos n))
              ∙ cong (act 16384) e ∙ rUnitℤ· A (pos 16384))
            ∙ rUnitℤ· A (pos 4)

          binary : (n : ℕ) → act n candidate ≡ H.1g → act n b ≡ H.1g
          binary n e = sym (IsGroupHom.pres· (snd (L.scale n)) b y
            ∙ cong (act n b H.·_) (odd n e) ∙ H.·IdR _) ∙ e

      abstract
        at-sixteen : Test.Detects 16
        at-sixteen n e = sym (mod-idempotent {n = 16} n)
          ∙ cong (_mod 16) (sym (·-identityˡ (n mod 16)))
          ∙ sym (mod·mod≡mod 16 225 n)
          ∙ det (225 · n) (cong (λ k → act k x) (·-comm 225 n)
            ∙ multiply A x n 225 ∙ binary n e)

        at-fifteen : Test.Detects 15
        at-fifteen n e = cong (_mod 15) (sym (·-identityʳ n)) ∙ sym (reduce 14 (1 , tt) n)
          ∙ cong fst (M.mono {x = pos n ℤ[ ℤGroup/ 15 ]· (1 , tt)} {y = (0 , tt)}
            (homPresℤ· N.hom (1 , tt) (pos n) ∙ cong (act n) (H.·IdR y) ∙ odd n e))

        apart : Test.Apart 239
        apart i e = separate i (cong₂ _+_ (at-sixteen _ e) (at-fifteen _ e))

        distinct : {i j : Fin 240} → act (fst i) candidate ≡ act (fst j) candidate → i ≡ j
        distinct {i} {j} e = toℕ-injective {k = 240} (Test.distinct 239 apart i j e)

      powers : Fin 240 ↪ fst A
      powers = (λ i → act (fst i) candidate) , injEmbedding H.is-set distinct

-- Choose the two-primary input from the projection and the odd
-- classes from the two independent projective obstructions.
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-assoc; ·-comm; ·-identityˡ)
open import Cubical.Data.Nat.Mod using (_mod_; mod-idempotent; mod·mod≡mod;
  ≡remainder+quotient; quotient_/_; zero-charac-gen)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.Stable using (K; bridge)
open import StemSeven.StableTorsion using (module Stable)
open import StemSeven.CoprimeThreeFive using (coprime)
open import StemSeven.Synthesis using (AtOne; module SS)
open import StemSeven.LocalTests using (Class₃)

import StemSeven.Divisibility as Div

private
  open IsGroupHom
  f = GroupEquiv→GroupHom bridge
  g = GroupEquiv→GroupHom (invGroupEquiv bridge)
  abstract
    comm : TT.Comm K
    comm x y = sym (secEq (fst bridge) _) ∙ cong (fst f)
      (pres· (snd g) x y ∙ π'-comm 14 {A = S₊∙ 9} (fst g x) (fst g y)
      ∙ sym (pres· (snd g) y x)) ∙ secEq (fst bridge) _

    divide : (m n : ℕ) → n mod (suc m) ≡ 0 → n ≡ suc m · (quotient n / suc m)
    divide m n e = sym (≡remainder+quotient (suc m) n)
      ∙ cong (_+ (suc m · (quotient n / suc m))) e

    combine : (n : ℕ) → n mod 16 ≡ 0 → n mod 15 ≡ 0 → n mod 240 ≡ 0
    combine n p q = cong (_mod 240) (divide 15 n p ∙ cong (16 ·_) (divide 14 k r)
      ∙ ·-assoc 16 15 (quotient k / 15) ∙ ·-comm 240 (quotient k / 15)) ∙ zero-charac-gen 240 (quotient k / 15)
      where
      k : ℕ
      k = quotient n / 16
      r : k mod 15 ≡ 0
      r = sym (mod-idempotent {n = 15} k)
        ∙ cong (_mod 15) (sym (·-identityˡ (k mod 15))) ∙ sym (mod·mod≡mod 15 16 k)
        ∙ cong (_mod 15) (sym (divide 15 n p)) ∙ q

module On (period : Period K 737280) (σ : fst K) (det : Div.On.Detects K σ 16)
  (a : Class₃) (z : fst K) (q : pos 5 ℤ[ K ]· z ≡ SS.1g) (nz : ¬ z ≡ SS.1g) where
  ρ = fst a
  odd = ρ SS.· z
  private
    p = fst (snd a)
    act : ℕ → fst K → fst K
    act n = pos n ℤ[ K ]·_
    split : (n : ℕ) → act n odd ≡ act n ρ SS.· act n z
    split n = pres· (snd (Stable.scale n)) ρ z
    abstract
      order : act 15 odd ≡ SS.1g
      order = split 15 ∙ cong₂ SS._·_
        (multiply K ρ 5 3 ∙ cong (act 5) p ∙ rUnitℤ· K (pos 5))
        (multiply K z 3 5 ∙ cong (act 3) q ∙ rUnitℤ· K (pos 3)) ∙ SS.·IdL _
      at3 : ¬ act 5 odd ≡ SS.1g
      at3 e = snd (snd a) (coprime K ρ p
        (sym (split 5 ∙ cong (act 5 ρ SS.·_) q ∙ SS.·IdR _) ∙ e))
      at5 : ¬ act 3 odd ≡ SS.1g
      at5 e = nz (coprime K z
        (sym (split 3 ∙ cong (SS._· act 3 z) p ∙ SS.·IdL _) ∙ e) q)

  module Consecutive = ConsecutivePowers.On K comm period σ det odd order at3 at5
  open Consecutive public using (candidate; powers; apart; distinct)
  abstract
    divides : Div.On.Detects K candidate 240
    divides n e = combine n (Consecutive.at-sixteen n e) (Consecutive.at-fifteen n e)

    chart : Bound 240 (fst K) → AtOne K candidate
    chart bound = Div.On.Short.equivalence K candidate apart bound ,
      Div.On.Short.at-one K candidate apart bound
