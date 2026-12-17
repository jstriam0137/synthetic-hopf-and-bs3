{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaResidue where

-- The companion bracket ⟨α₁(9),α₁(12),3ι₁₅⟩ in π₁₆(S⁹)
-- consists of a full coset modulo three. Reading it by 80 removes
-- its indeterminacy while retaining the residue up to sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Vanishing using (fourth-stem)
open import HigherStems.HopfPrimary using (σ)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import TenthSuspensions using (A)
open import TenthDescent using (E₆)
open import BetaTriple using (module Shift; Candidate; Member; exists; post; post-three)
import BetaTriple
import BetaFive as Five
import BetaSeven as Seven
import TodaTorsion

G = π'Gr 15 (S₊∙ 9)
read = Torsion.scale G (π'-comm 14 {A = S₊∙ 9}) 80
private
  open IsGroupHom
  module C = Shift.Companion
  module U = GroupStr (snd G)
  module V = GroupStr (snd (A 6))
  module Chart₇ = Chart 239 G (seventh-stem 0)
  σ₉ = ST.∣ σ 0 ∣₂

  abstract
    pre : (x : fst G) → fst C.pre x ≡ pos 3 ℤ[ G ]· x
    pre = ST.elim (λ _ → ST.isSetPathImplicit) (suspended-source-degree 14 3)

    left : (x : fst G) → isInKer read (fst C.pre x)
    left x = cong (fst read) (pre x) ∙ sym (multiply G x 80 3) ∙ Chart₇.period x

    right : (x : fst C.R) → isInKer read (fst C.post x)
    right x = cong (fst read) (cong (fst C.post) (isContr→isProp (fourth-stem 6) x _)
      ∙ pres1 (snd C.post)) ∙ pres1 (snd read)

    kernel : (x : fst G) → isInKer read x → C.Coset U.1g x
    kernel x p = let v = Chart₇.divide 79 3 refl x p in
      T.∣ fst v , GroupStr.1g (snd C.R) , cong (fst C.pre (fst v) U.·_)
        (U.·IdL _ ∙ pres1 (snd C.post)) ∙ U.·IdR _ ∙ pre (fst v) ∙ snd v ∣₁

  module R = C.Read read left right

residue : fst G
residue = R.value exists

abstract
  computes : (c : Candidate) → residue ≡ pos 80 ℤ[ G ]· fst c
  computes = R.computes exists

  three : pos 3 ℤ[ G ]· residue ≡ U.1g
  three = T.rec (U.is-set _ _) (λ c → cong (pos 3 ℤ[ G ]·_) (computes c)
    ∙ sym (multiply G (fst c) 3 80) ∙ Chart₇.period _) exists

  exact : (x : fst G) → Member x ≡ (pos 80 ℤ[ G ]· x ≡ residue)
  exact = R.exact exists kernel

  zero : Member U.1g ≡ (residue ≡ U.1g)
  zero = exact U.1g ∙ hPropExt (U.is-set _ _) (U.is-set _ _)
    (λ p → sym p ∙ pres1 (snd read)) (λ p → pres1 (snd read) ∙ sym p)

private
  generates : (x : fst G) → Σ[ n ∈ ℕ ] pos n ℤ[ G ]· σ₉ ≡ x
  generates x = fst (invEq (fst (seventh-stem 0)) x) ,
    cong (pos (fst (invEq (fst (seventh-stem 0)) x)) ℤ[ G ]·_) (sym (seventh-stem-at-one 0))
      ∙ Chart₇.generates x

  module F = TodaTorsion.CyclicImage post σ₉ generates 1 (post-three σ₉)
  module H = TodaTorsion.CyclicImage read σ₉ generates 1
    (sym (multiply G σ₉ 3 80) ∙ Chart₇.period _)

  index : fst G → Fin 3
  index x = pos (fst (generates x)) ℤ[ ℤGroup/ 3 ]· (1 , tt)

  abstract
    post-index : (x : fst G) → F.map (index x) ≡ fst post x
    post-index x = homPresℤ· F.hom (1 , tt) (pos (fst (generates x)))
      ∙ cong (pos (fst (generates x)) ℤ[ A 6 ]·_) (V.·IdR (fst post σ₉))
      ∙ sym (homPresℤ· post σ₉ (pos (fst (generates x)))) ∙ cong (fst post) (snd (generates x))

    read-index : (x : fst G) → H.map (index x) ≡ fst read x
    read-index x = homPresℤ· H.hom (1 , tt) (pos (fst (generates x)))
      ∙ cong (pos (fst (generates x)) ℤ[ G ]·_) (U.·IdR (fst read σ₉))
      ∙ sym (homPresℤ· read σ₉ (pos (fst (generates x)))) ∙ cong (fst read) (snd (generates x))

  abstract
    inject : ¬ isInKer post σ₉ → isInjective F.hom
    inject nz (0 , _) p = toℕ-injective {k = 3} refl
    inject nz (1 , _) p = Empty.rec (nz (sym (V.·IdR _) ∙ p))
    inject nz (2 , _) p = Empty.rec (nz (sym (V.·IdR _) ∙ pres· (snd F.hom) (2 , tt) (2 , tt)
      ∙ cong₂ V._·_ p p ∙ V.·IdR _))
    inject nz (suc (suc (suc _)) , p) _ = Empty.rec p

    force : ¬ isInKer post σ₉ → (c : Candidate) → isInKer post (fst c) → residue ≡ U.1g
    force nz (x , q) p = computes (x , q) ∙ sym (read-index x)
      ∙ cong H.map (inject nz (index x) (post-index x ∙ p))

abstract
  -- Two separate nonvanishing tests, one stable and one unstable.
  criterion : (x : fst (A 5)) → Five.Member x →
    (¬ (pos 3 ℤ[ A 5 ]· x ≡ 1π' 15)) ≡ ((¬ (residue ≡ U.1g)) × (¬ isInKer post σ₉))
  criterion x p = hPropExt (isPropΠ λ _ → Empty.isProp⊥)
    (λ u v → cong₂ _,_ (funExt λ y → Empty.isProp⊥ (fst u y) (fst v y))
      (funExt λ y → Empty.isProp⊥ (snd u y) (snd v y)))
    (λ nz → (λ r → nz (transport (sym (BetaTriple.criterion x p
      (U.1g , transport (sym zero) r))) (pres1 (snd post)))) ,
      (λ r → T.rec Empty.isProp⊥ (λ c → nz (transport (sym (BetaTriple.criterion x p c))
        (F.vanish r (fst c)))) exists))
    (λ { (r , s) t → T.rec Empty.isProp⊥ (λ c → r (force s c
      (transport (BetaTriple.criterion x p c) t))) exists })

  detects : ((z : fst (A 6)) → isInKer E₆ z → pos 3 ℤ[ A 6 ]· z ≡ V.1g) →
    ¬ (residue ≡ U.1g) → ¬ isInKer post σ₉ → ¬ (Seven.β₁ ≡ 1π' 17)
  detects exponent r s q = T.rec Empty.isProp⊥
    (λ c → BetaTriple.detects exponent c (λ p → r (force s c p)) q) exists

-- Every class whose residue is nonzero tests the same vanishing
-- proposition. This also compares two such classes without fixing
-- the relative sign of the generators.
abstract
  same-test : (x : fst G) → ¬ isInKer read x → isInKer post x ≡ isInKer post σ₉
  same-test x nz = hPropExt (V.is-set _ _) (V.is-set _ _)
    (λ p → step (index x) (λ q → nz (sym (read-index x) ∙ q)) (post-index x ∙ p))
    (λ p → F.vanish p x)
    where
    step : (i : Fin 3) → ¬ isInKer H.hom i → isInKer F.hom i → isInKer post σ₉
    step (0 , _) q _ = Empty.rec (q refl)
    step (1 , _) q p = sym (V.·IdR _) ∙ p
    step (2 , _) q p = sym (V.·IdR _) ∙ pres· (snd F.hom) (2 , tt) (2 , tt)
      ∙ cong₂ V._·_ p p ∙ V.·IdR _
    step (suc (suc (suc _)) , p) _ _ = Empty.rec p
