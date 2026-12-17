{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSquareEta where

-- Double suspension on π₁₇(S⁷) and the image of the Whitehead square
-- of S⁹ after precomposition with the square of η.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; _≃_)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (ℕ; snotz; ·-comm) renaming (_·_ to _*_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; invGroupEquiv; GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; isPropBound; isPropImageBound)
open import StemSeven.TorsionTransfer using (module Torsion)
open import CyclicKernel using (module TwoCosets)
open import StemSeven.Cyclic120 using (module Chart)
import StemSeven.EtaPre as Pre
import StemSeven.Signs as Signs
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableSecond using (second-stem)
open import LowProducts using (η; η²; ν; η·η²)
open import UnstableInvolution using (unique)
open import HopfLiftDesuspension using (suspend-composite-at)
open import BS3OctonionicProjection using (projection)
open import StableStems.SeventhRange using () renaming (projection to σ)
import NineWhitehead as W
import OctonionicSplitting as Oct
import TenthSuspensions as E
import TenthKernels as K
import OctonionicSquare as O
open O.Tenth using (module X; double; aη)
open X using (D; F; G; bottom; top)

private
  open IsGroupHom
  module A = GroupStr (snd D)
  module B = GroupStr (snd G)
  module C = GroupStr (snd F)
  module J = GroupStr (snd (E.A 9))
  module S = Signs.At G
  module R = Signs.At F
  module U = Signs.At (E.A 9)
  module H = K.K₈.C
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 16
  post = π'∘∙Hom 17 projection
  attach = E.Eight.Current.attaching
  e = fst (Oct.splitting 16)
  read : GroupHom G F
  read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (Oct.splitting 16)))
    (fst , makeIsGroupHom (λ _ _ → refl))

  abstract
    tail : (d : fst D) → fst e (C.1g , d) ≡ fst E₇ d
    tail d = Oct.formula 16 C.1g d
      ∙ cong (B._· fst E₇ d) (pres1 (snd post)) ∙ B.·IdL _

    inject : (x y : fst D) → fst E₇ x ≡ fst E₇ y → x ≡ y
    inject x y p = cong snd (sym (retEq e _) ∙ cong (invEq e)
      (tail x ∙ p ∙ sym (tail y)) ∙ retEq e _)

    first : (b : fst F) (d : fst D) → fst read (X.value b d) ≡ b
    first b d = cong fst (cong (invEq e) (sym (Oct.formula 16 b (A.inv d)
      ∙ cong (fst post b B.·_) (presinv (snd E₇) d))) ∙ retEq e _)

    -- If k times w₈ν₁₅ is a suspension, then 2kν₁₅ vanishes.
    even : (k : ℕ) (d : fst D) → pos k ℤ[ G ]· K.K₈.u ≡ fst E₇ d →
      pos 2 ℤ[ F ]· (pos k ℤ[ F ]· top) ≡ C.1g
    even k d p = sym (multiply F top 2 k) ∙ cong (λ n → pos n ℤ[ F ]· top) (·-comm 2 k)
      ∙ sym (first _ _) ∙ R.zero (R.map read (X.power k))
        (cong (fst read) (cong (pos k ℤ[ G ]·_) (sym K.mark-eight) ∙ p ∙ sym (tail d))
          ∙ cong fst (retEq e _))

    twelve : ¬ (pos 12 ℤ[ F ]· top ≡ C.1g)
    twelve p = snotz (H.detect 12 (cong (pos 12 ℤ[ F ]·_) (third-stem-at-one 10) ∙ p))

    self-inverse : {Y : Group₀} (x : fst Y) →
      pos 2 ℤ[ Y ]· x ≡ GroupStr.1g (snd Y) → GroupStr.inv (snd Y) x ≡ x
    self-inverse {Y} x p = sym (GroupTheory.invUniqueL Y (sym (Signs.At.double Y x) ∙ p))

    signed : (x y : fst G) → S.Signed x y → pos 2 ℤ[ G ]· y ≡ B.1g → x ≡ y
    signed x y (inl p) q = p
    signed x y (inr p) q = p ∙ self-inverse {Y = G} y q

-- The only possible nonzero class lost under E² is 12δν₁₄.
obstruction : fst D
obstruction = pos 12 ℤ[ D ]· bottom

private
  abstract
    mark : fst E₇ obstruction ≡ pos 12 ℤ[ G ]· K.K₈.u
    mark = sym (self-inverse {Y = G} (fst E₇ obstruction) two)
      ∙ sym (cong (B._· B.inv (fst E₇ obstruction))
        (cong (fst post) (H.period top) ∙ pres1 (snd post)) ∙ B.·IdL _)
      ∙ signed _ _ (X.power 12) order
      ∙ cong (pos 12 ℤ[ G ]·_) (sym K.mark-eight)
      where
      order : pos 2 ℤ[ G ]· (pos 12 ℤ[ G ]· X.square) ≡ B.1g
      order = sym (multiply G X.square 2 12)
        ∙ cong (pos 24 ℤ[ G ]·_) (sym K.mark-eight) ∙ K.K₈.period
      two : pos 2 ℤ[ G ]· fst E₇ obstruction ≡ B.1g
      two = sym (homPresℤ· E₇ obstruction (pos 2))
        ∙ cong (fst E₇) (sym (multiply D bottom 2 12)
          ∙ snd (X.necessary 24 (cong (pos 24 ℤ[ G ]·_) (sym K.mark-eight) ∙ K.K₈.period)))
        ∙ pres1 (snd E₇)

    coefficient : (k : ℕ) (d : fst D) → pos k ℤ[ G ]· K.K₈.u ≡ fst E₇ d →
      (d ≡ A.1g) ⊎ (d ≡ obstruction)
    coefficient k d p = Sum.rec
      (λ q → inl (inject _ _ (sym image ∙ cong (fst attach) q
        ∙ pres1 (snd attach) ∙ sym (pres1 (snd E₇)))))
      (λ q → inr (inject _ _ (sym image ∙ cong (fst attach) q
        ∙ homPresℤ· attach top (pos 12)
        ∙ cong (pos 12 ℤ[ G ]·_) (sym K.mark-eight) ∙ sym mark)))
      (unique (third-stem 10) _ _ twelve (sym (multiply F top 2 12) ∙ H.period top) (even k d p))
      where
      image : fst attach (pos k ℤ[ F ]· top) ≡ fst E₇ d
      image = homPresℤ· attach top (pos k) ∙ cong (pos k ℤ[ G ]·_) (sym K.mark-eight) ∙ p

abstract
  kernel : (d : fst D) → isInKer double d ≡ T.∥ (d ≡ A.1g) ⊎ (d ≡ obstruction) ∥₁
  kernel d = hPropExt (J.is-set _ _) T.squash₁
    (λ p → T.map (λ { (i , q) → coefficient (fst i) d q })
      (transport (K.K₈.kernel (fst E₇ d)) p))
    (T.rec (J.is-set _ _) (Sum.rec (λ p → cong (fst double) p ∙ pres1 (snd double))
      (λ p → cong (fst double) p ∙ cong (fst E.E₈) mark ∙
        transport (sym (K.K₈.kernel _)) T.∣ (12 , tt) , refl ∣₁)))

  obstruction-zero : (obstruction ≡ A.1g) ≡ (aη ≡ A.1g)
  obstruction-zero = hPropExt (A.is-set _ _) (B.is-set _ _)
    (λ p → sym mark ∙ cong (fst E₇) p ∙ pres1 (snd E₇))
    (λ q → inject _ _ (mark ∙ q ∙ sym (pres1 (snd E₇)))) ∙ O.Tenth.remaining

-- The image has exactly two cosets, separated by the twelfth
-- multiple of the top coordinate. The translation has a carry.
σν : fst (E.A 9)
σν = fst E.E₈ (fst post top)

module Cosets = TwoCosets double σν

private
  test = compGroupHom read (Torsion.scale F (π'-comm 16 {A = S₊∙ 15}) 12)
  push = compGroupHom post E.E₈
  abstract
    kill : (x : fst G) → isInKer E.E₈ x → isInKer test x
    kill x p = T.rec (C.is-set _ _) (λ { (i , q) → cong (fst test) (sym q)
      ∙ homPresℤ· test K.K₈.u (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ F ]·_) one ∙ rUnitℤ· F _ }) (transport (K.K₈.kernel x) p)
      where
      one : isInKer test K.K₈.u
      one = sym (homPresℤ· read K.K₈.u (pos 12))
        ∙ cong (fst read) (sym mark ∙ sym (tail obstruction)) ∙ cong fst (retEq e _)

    separate : (d : fst D) → fst double d ≡ σν → pos 12 ℤ[ F ]· top ≡ C.1g
    separate d p = cong (pos 12 ℤ[ F ]·_) (sym (first top d)) ∙ kill (X.value top d)
      (pres· (snd E.E₈) _ _ ∙ cong (σν J.·_) (presinv (snd E.E₈) _ ∙ cong J.inv p) ∙ J.·InvR _)

abstract
  outside : ¬ isInIm double σν
  outside w = twelve (T.rec (C.is-set _ _) (λ { (d , p) → separate d p }) w)

  carry : pos 2 ℤ[ E.A 9 ]· σν ≡ fst double bottom
  carry = sym (homPresℤ· push top (pos 2)) ∙ GroupTheory.·CancelR (E.A 9) (J.inv (fst double bottom))
    (cong (fst push (pos 2 ℤ[ F ]· top) J.·_) (sym (presinv (snd E.E₈) (fst E₇ bottom)))
      ∙ sym (pres· (snd E.E₈) _ _)
      ∙ cong (fst E.E₈) (cong (X.value _) (sym (A.·IdR bottom)))
      ∙ U.zero (U.map E.E₈ (X.power 1))
        (cong (fst E.E₈) (cong (pos 1 ℤ[ G ]·_) (sym K.mark-eight))
          ∙ transport (sym (K.K₈.kernel _)) T.∣ (1 , tt) , refl ∣₁)
      ∙ sym (J.·InvR _))

  covers : (x : fst (E.A 9)) → Cosets.Covered x
  covers x = T.rec T.squash₁ (λ { (u , p) →
    subst Cosets.Covered (cong (fst E.E₈) (secEq e u) ∙ p)
      (both (fst (invEq e u)) (snd (invEq e u))) }) (E.onto-eight x)
    where
    first-axis : (b : fst F) → Cosets.Covered (fst push b)
    first-axis b = let n = fst (invEq (fst (third-stem 10)) b) in
      subst Cosets.Covered (sym (homPresℤ· push top (pos n))
        ∙ cong (fst push) (cong (pos n ℤ[ F ]·_) (sym (third-stem-at-one 10)) ∙ H.generates b))
        (Cosets.powers bottom carry n)

    both : (b : fst F) (d : fst D) → Cosets.Covered (fst E.E₈ (fst e (b , d)))
    both b d = subst Cosets.Covered
      (sym (pres· (snd E.E₈) (fst post b) (fst E₇ d)) ∙ cong (fst E.E₈) (sym (Oct.formula 16 b d)))
      (Cosets.shift (fst push b) (first-axis b) d)

-- A set equivalence. Twice the second representative is E²(δν₁₄).
chart : fst Cosets.P ≃ fst (E.A 9)
chart = Cosets.chart outside covers

abstract
  bounds : (k : ℕ) → ImageBound k (fst double) ≡ Bound (2 * k) (fst (E.A 9))
  bounds k = hPropExt (isPropImageBound k (fst double)) (isPropBound (2 * k) (fst (E.A 9))) (O.Tenth.from-image k)
    (λ small → Cosets.cancel outside k (subst (λ m → Bound m (fst (E.A 9))) (·-comm 2 k) small))

-- The two terms in the desuspension of w₉η₁₇².
six : fst D
six = pos 6 ℤ[ D ]· bottom

η·σ·η² : fst D
η·σ·η² = ST.map (_∘∙ η² 11) W.bottom

lift : fst D
lift = six A.· A.inv η·σ·η²

private
  module Two = Chart 1 (π'Gr 16 (S₊∙ 15)) (second-stem 11)
  module AB = Signs.At.Abelian D (π'-comm 15 {A = S₊∙ 7})
  pre = Pre.With.At.by (η² 12) (S₊∙ 9)
  E² = compGroupHom (suspMapπ'Hom {A = S₊∙ 7} 14) (suspMapπ'Hom {A = S₊∙ 8} 15)
  p₉ = π'∘∙Hom 18 (σ 0)

  abstract
    natural : (d : π' 15 (S₊∙ 7)) → fst double (ST.map (_∘∙ η² 11) d) ≡ fst pre (fst E² d)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (cong (suspMap 17) (suspend-composite-at 14 16 u (η² 11))
        ∙ suspend-composite-at 15 17 (suspMap 14 u) (η² 12))

    left : fst pre W.ησ ≡ fst double η·σ·η²
    left = cong (fst pre) (sym W.desuspend) ∙ sym (natural W.bottom)

    -- Six times the oriented square relation gives 12σν = E²(6δν).
    relation : fst E.E₈ (fst post (pos 12 ℤ[ F ]· top)) ≡ fst double six
    relation = cong (fst push) (multiply F top 6 2) ∙ homPresℤ· push _ (pos 6)
      ∙ cong (pos 6 ℤ[ E.A 9 ]·_) (homPresℤ· push top (pos 2) ∙ carry)
      ∙ sym (homPresℤ· double bottom (pos 6))

    right : fst pre W.L.ση ≡ fst double six
    right = cong ∣_∣₂ (∘∙-assoc (σ 0) (η 13) (η² 13))
      ∙ cong (fst p₉) (η·η² 11)
      ∙ homPresℤ· p₉ ∣ ν 11 ∣₂ (pos 12)
      ∙ cong (pos 12 ℤ[ E.A 9 ]·_) (sym (cong ∣_∣₂ (suspend-composite-at 14 17 projection (ν 10))))
      ∙ sym (homPresℤ· E.E₈ (fst post top) (pos 12))
      ∙ cong (fst E.E₈) (sym (homPresℤ· post top (pos 12))) ∙ relation

    two : pos 2 ℤ[ D ]· η·σ·η² ≡ A.1g
    two = sym (homPresℤ· h ∣ η² 11 ∣₂ (pos 2))
      ∙ cong (fst h) (Two.period ∣ η² 11 ∣₂) ∙ pres1 (snd h)
      where
      h : GroupHom (π'Gr 16 (S₊∙ 15)) D
      h = π'∘∙Hom 16 (η 4 ∘∙ projection)

abstract
  formula : K.K₉.u ≡ fst double lift
  formula = K.mark-nine ∙ cong (fst pre) (sym W.square)
    ∙ pres· (snd pre) W.L.ση (GroupStr.inv (snd W.W.G) W.ησ)
    ∙ cong₂ J._·_ right (presinv (snd pre) W.ησ ∙ cong J.inv left
        ∙ sym (presinv (snd double) η·σ·η²))
    ∙ sym (pres· (snd double) _ _)

  twice : pos 2 ℤ[ D ]· lift ≡ obstruction
  twice = pres· (snd AB.twice) six (A.inv η·σ·η²)
    ∙ cong₂ A._·_ (sym (multiply D bottom 2 6))
      (presinv (snd AB.twice) η·σ·η² ∙ cong A.inv two ∙ GroupTheory.inv1g D)
    ∙ A.·IdR _

-- The only possible nonzero element of the kernel is twice our
-- chosen lift. A lift equal to twice itself must vanish.
abstract
  reflects : K.K₉.u ≡ J.1g → lift ≡ A.1g
  reflects p = T.rec (A.is-set _ _) (Sum.rec (λ q → q)
      (λ q → GroupTheory.1gUniqueL D lift
        (sym (Signs.At.double D lift) ∙ twice ∙ sym q)))
    (transport (kernel lift) (sym formula ∙ p))

  criterion : (K.K₉.u ≡ J.1g) ≡ (six ≡ η·σ·η²)
  criterion = hPropExt (J.is-set _ _) (A.is-set _ _)
    (λ p → GroupTheory.·CancelR D (A.inv η·σ·η²) (reflects p ∙ sym (A.·InvR _)))
    (λ q → formula ∙ cong (fst double) (cong (A._· A.inv η·σ·η²) q ∙ A.·InvR _)
      ∙ pres1 (snd double))

  from-extra : ¬ (aη ≡ A.1g) → ¬ (K.K₉.u ≡ J.1g)
  from-extra nz p = nz (transport obstruction-zero
    (sym twice ∙ cong (fst AB.twice) (reflects p) ∙ pres1 (snd AB.twice)))
