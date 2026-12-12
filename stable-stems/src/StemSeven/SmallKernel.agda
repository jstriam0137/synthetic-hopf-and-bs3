{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SmallKernel where

-- Given a class annihilated by 32, label its 32 powers. A collision
-- yields a nonzero residue in the kernel of the resulting cyclic
-- homomorphism. Every such residue generates 16 as a multiple.
-- The same argument works with 9 and 3. No equality test in the
-- target group and no lower bound on its size are required.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _≡ᵇ_; ≡ᵇ→≡)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool.Base using (Bool; Bool→Type; true; false; _or_; if_then_else_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; Labels)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Residues using (all; each; reduce)
import StemThree.CyclicPower as Powers
import StemSeven.TorsionTransfer as TT

private
  open IsGroupHom

  pick : ℕ → (ℕ → Bool) → ℕ
  pick 0 f = 0
  pick (suc k) f = if f (suc k) then suc k else pick k f

  module Check (n : ℕ) (target : Fin (suc n)) where
    N = suc n
    R = ℤGroup/ N
    module Z = GroupStr (snd R)
    check : ℕ → ℕ → Bool
    check r k = ((k · r) mod N) ≡ᵇ fst target

    find : ℕ → ℕ
    find r = pick n (check r)

    good : ℕ → Bool
    good r = (r ≡ᵇ 0) or (check r (find r))

    Valid = Bool→Type (all N good)

    hit : Valid → (i : Fin N) → ¬ i ≡ Z.1g → pos (find (fst i)) ℤ[ R ]· i ≡ target
    hit valid (0 , p) nz = Empty.rec (nz (toℕ-injective {k = N} refl))
    hit valid (suc j , p) nz = toℕ-injective {k = N}
      (reduce n (suc j , p) (find (suc j)) ∙ ≡ᵇ→≡ (each N good valid (suc j , p)))

  times : ℕ → ℕ → ℕ → ℕ
  times m p 0 = m
  times m p (suc k) = times m p k · p

module On (A : Group₀) (comm : TT.Comm A) where
  module L = TT.Torsion A comm
  private
    module H = GroupStr (snd A)
    act : ℕ → fst A → fst A
    act n x = pos n ℤ[ A ]· x

    module Test (n : ℕ) (target : Fin (suc n)) (valid : Check.Valid n target)
      (x : fst A) (period : act (suc n) x ≡ H.1g) where
      open Check n target
      module P = Powers.Generated A x n period

      family : Fin N → fst (L.group N)
      family i = P.map i , homPresℤ· (L.scale N) x (pos (fst i))
        ∙ cong (act (fst i)) period ∙ rUnitℤ· A (pos (fst i))

      pair : (i j : Fin N) → ¬ i ≡ j → P.map i ≡ P.map j → act (fst target) x ≡ H.1g
      pair i j different same = cong P.map (sym (hit valid z nz))
        ∙ homPresℤ· P.hom z (pos k) ∙ cong (act k) zero ∙ rUnitℤ· A (pos k)
        where
        z = Z.inv i Z.· j
        k = find (fst z)
        nz : ¬ z ≡ Z.1g
        nz e = different (GroupTheory.·CancelL R (Z.inv i) (Z.·InvL i ∙ sym e))
        zero : P.map z ≡ H.1g
        zero = pres· (snd P.hom) _ j
          ∙ cong₂ H._·_ (presinv (snd P.hom) i) (sym same) ∙ H.·InvL (P.map i)

      shorten : (m : ℕ) → m < N → Bound m (fst (L.group N)) → act (fst target) x ≡ H.1g
      shorten m lt b = T.rec (H.is-set _ _) check-label (b N family)
        where
        check-label : Labels m family → act (fst target) x ≡ H.1g
        check-label (label , sound) with pigeonhole lt label
        ... | i , j , d , e = pair i j d (cong fst (sound i j e))

    module Iterate (m p : ℕ)
      (step : (x : fst A) → act (m · p) x ≡ H.1g → act m x ≡ H.1g) where
      shorten : (k : ℕ) (x : fst A) → act (times m p k) x ≡ H.1g → act m x ≡ H.1g
      shorten 0 x e = e
      shorten (suc k) x e = step x (multiply A x m p ∙ shorten k (act p x)
        (sym (multiply A x (times m p k) p) ∙ e))

      bound : (k : ℕ) → Bound m (fst (L.group (m · p))) → Bound m (fst (L.group (times m p k)))
      bound k b l f = T.map (λ { (c , d) → c , λ i j e →
        kerGroup≡ (L.scale (times m p k)) (cong fst (d i j e)) }) (b l (λ i → include (f i)))
        where
        include : fst (L.group (times m p k)) → fst (L.group (m · p))
        include (x , e) = x , multiply A x m p ∙ homPresℤ· (L.scale m) x (pos p)
          ∙ cong (act p) (shorten k x e) ∙ rUnitℤ· A (pos p)

  abstract
    halve : Bound 16 (fst (L.group 32)) →
      (x : fst A) → act 32 x ≡ H.1g → act 16 x ≡ H.1g
    halve b x e = Test.shorten 31 (16 , tt) tt x e 16 (15 , refl) b

    third : Bound 3 (fst (L.group 9)) →
      (x : fst A) → act 9 x ≡ H.1g → act 3 x ≡ H.1g
    third b x e = Test.shorten 8 (3 , tt) tt x e 3 (5 , refl) b

    binary : Bound 16 (fst (L.group 32)) → Bound 16 (fst (L.group 16384))
    binary b = Iterate.bound 16 2 (halve b) 10 b

    ternary : Bound 3 (fst (L.group 9)) → Bound 3 (fst (L.group 27))
    ternary b = Iterate.bound 3 3 (third b) 2 b
