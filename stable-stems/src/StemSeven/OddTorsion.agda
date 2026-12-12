{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddTorsion where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.TorsionTransfer as TT

private
  module FifteenTorsion where
    -- The two CRT idempotents 6 and 10 give canonical charts relative
    -- to a choice of generator of the cyclic group of order fifteen.
    open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
    open import Cubical.Data.Nat.Base using (ℕ; suc; _·_; _≡ᵇ_)
    open import Cubical.Data.Nat.Properties using (≡→≡ᵇ; ≡ᵇ→≡)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Bool.Base using (Bool; Bool→Type; true; false; not; _or_)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Unit using (tt)
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin)
    open import StemSeven.Residues using (each; all; reduce)
    import StemThree.CyclicPower as Powers

    private
      T = ℤGroup/ 15
      module V = GroupStr (snd T)
      open IsGroupHom

      apply : (a b : Bool) → Bool→Type (not a or b) → Bool→Type a → Bool→Type b
      apply true b pr p = pr

      module Checks (n p : ℕ) (k : Fin 15) where
        d = suc n
        project : Fin 15 → Fin d
        project y = ℤ→Fin n (pos (fst y))
        test : ℕ → Bool
        test r = (((r · fst k) mod 15) mod d) ≡ᵇ r
        hit : ℕ → Bool
        hit r = ((((r mod d) · fst k) mod 15) ≡ᵇ r)
        killed : ℕ → Bool
        killed r = ((p · r) mod 15) ≡ᵇ 0
        cover : ℕ → Bool
        cover r = not (killed r) or hit r

    module On (A : Group₀) (comm : TT.Comm A) (chart : GroupEquiv T A) where
      module L = TT.Torsion A comm
      private
        f = GroupEquiv→GroupHom chart
        back = invEq (fst chart)
        module W = GroupStr (snd A)

        module At (n p : ℕ) (k : Fin 15)
          (close : pos (suc n) ℤ[ T ]· k ≡ V.1g) (period : pos p ℤ[ T ]· k ≡ V.1g)
          (a : Bool→Type (all (suc n) (Checks.test n p k)))
          (b : Bool→Type (all 15 (Checks.cover n p k))) where
          open Checks n p k
          module P = Powers.Generated T k n close
          g = compGroupHom P.hom f
          rep : (i : Fin d) → project (P.map i) ≡ i
          rep i = toℕ-injective {k = d} (cong (_mod d) (reduce 14 k (fst i))
            ∙ ≡ᵇ→≡ (each d test a i))
          surj : (j : Fin 15) → pos p ℤ[ T ]· j ≡ V.1g → P.map (project j) ≡ j
          surj j null = toℕ-injective {k = 15} (reduce 14 k (fst (project j))
            ∙ ≡ᵇ→≡ (apply (killed (fst j)) (hit (fst j)) (each 15 cover b j)
              (≡→≡ᵇ (sym (reduce 14 j p) ∙ cong fst null))))
          point : Fin d → fst (L.group p)
          point i = fst g i , (sym (homPresℤ· f (P.map i) (pos p))
            ∙ cong (fst f) (sym (multiply T k p (fst i))
              ∙ cong (λ r → pos r ℤ[ T ]· k) (Cubical.Data.Nat.Properties.·-comm p (fst i))
              ∙ multiply T k (fst i) p ∙ cong (pos (fst i) ℤ[ T ]·_) period ∙ rUnitℤ· T (pos (fst i)))
            ∙ pres1 (snd f))
          bij : BijectionIso (ℤGroup/ d) (L.group p)
          BijectionIso.fun bij = point , makeIsGroupHom (λ i j → kerGroup≡ (L.scale p) (pres· (snd g) i j))
          BijectionIso.inj bij i e = sym (rep i) ∙ cong project
            (sym (retEq (fst chart) _) ∙ cong back (cong fst e ∙ sym (pres1 (snd f)))
              ∙ retEq (fst chart) V.1g)
          BijectionIso.surj bij (y , r) = PT.∣ project (back y) , kerGroup≡ (L.scale p)
            (cong (fst f) (surj (back y) (sym (homPresℤ· (GroupEquiv→GroupHom (invGroupEquiv chart)) y (pos p))
              ∙ cong back r ∙ pres1 (snd (invGroupEquiv chart)))) ∙ secEq (fst chart) y) ∣₁

      five : GroupEquiv (ℤGroup/ 5) (L.group 5)
      five = BijectionIsoToGroupEquiv (At.bij 4 5 (6 , tt) refl refl tt tt)

      three : GroupEquiv (ℤGroup/ 3) (L.group 3)
      three = BijectionIsoToGroupEquiv (At.bij 2 3 (10 , tt) refl refl tt tt)

      nine : GroupEquiv (ℤGroup/ 3) (L.group 9)
      nine = BijectionIsoToGroupEquiv (At.bij 2 9 (10 , tt) refl refl tt tt)

-- At five the lower cyclic chart determines the torsion subgroup.
-- At three, sixteen times the quotient needs at most three labels.
-- This bounds all 9-torsion before the James boundary is resolved.
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; source-bound)
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import StemSeven.Projection using (G)
open import StemSeven.FromThree using (S; Fifteen)
open import StemSeven.SixBound using (module C)
open import StemSeven.SixKernel using (E)
open import StemSeven.SixOdd using (module Low; module High; module Six)
open import StemSeven.StableTorsion using (module At; module Stable)
open import StemSeven.SixteenQuotient using (period)

Readout = ImageBound 3 (pos 16 ℤ[ C.Q ]·_)

private
  H = High.group 9
  incl : GroupHom H G
  incl = fst , makeIsGroupHom (λ _ _ → refl)
  test = compGroupHom incl C.project

  top : Readout → ImageBound 3 (fst test)
  top b = image-via (fst test) (pos 16 ℤ[ C.Q ]·_) (λ { (x , r) →
    T.∣ fst C.project (pos 4 ℤ[ G ]· x) ,
      sym (homPresℤ· C.project (pos 4 ℤ[ G ]· x) (pos 16))
      ∙ cong (fst C.project) (sym (multiply G x 16 4) ∙ multiply G x 4 16
        ∙ snd (TT.inverse 9 16 4 7 refl) G x r) ∣₁ }) b

module On (i : Fifteen) where
  module A = FifteenTorsion.On S (π'-comm 8 {A = S₊∙ 3}) i

  private
    small : Bound 3 (fst (Low.group 9))
    small = group-equiv-bound A.nine (fin-bound 3)

    recover : (x : fst H) → isInKer test x → isInIm (Six.restriction 9) x
    recover (x , r) p = T.map (λ { (y , d) →
      (pos 10 ℤ[ S ]· y , sym (multiply S y 9 10) ∙ multiply S y 6 15
        ∙ cong (pos 6 ℤ[ S ]·_) (period i y) ∙ rUnitℤ· S (pos 6)) ,
      kerGroup≡ (High.scale 9) (homPresℤ· E y (pos 10) ∙ cong (pos 10 ℤ[ G ]·_) d
        ∙ cong (GroupStr._·_ (snd G) x) r ∙ GroupStr.·IdR (snd G) x) })
      (C.kernel x p)

  abstract
    bound : Readout → Bound 9 (fst H)
    bound b = extension-from-lift idGroupHom test (fst (Six.restriction 9))
      (top b) recover (source-bound (fst (Six.restriction 9)) small)

    stable-bound : Readout → Bound 9 (fst (Stable.group 9))
    stable-bound b = group-equiv-bound (At.equivalence 9) (bound b)

  five : GroupEquiv (Low.group 5) (Stable.group 5) →
    GroupEquiv (ℤGroup/ 5) (Stable.group 5)
  five = compGroupEquiv A.five

  three : GroupEquiv (Low.group 3) (Stable.group 3) →
    GroupEquiv (ℤGroup/ 3) (Stable.group 3)
  three = compGroupEquiv A.three

  nine : GroupEquiv (Low.group 9) (Stable.group 9) →
    GroupEquiv (ℤGroup/ 3) (Stable.group 9)
  nine = compGroupEquiv A.nine
