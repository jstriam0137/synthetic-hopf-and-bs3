{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenImage where

-- Multiplication by ν on the stable tenth stem has image generated
-- by the marked product αβ. Thus an upper bound follows from a
-- factorization through ν, and a single nonzero value detects αβ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Foundations.Pointed using (_∘∙_)
open import SuspensionComposition using (raise)
open ST using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isSurjective; isInIm)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (finite-cover-bound)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open import TenthSuspensions using (A; stable-ten)
open import TenthUnstable using (twenty-ten)
open import TenthMarks using (β₁)
open import ThirteenJames using (Stable)
open import ThirteenSeven using (stabilize; A₇)
open import ThirteenAlphaBeta using (αβ; post; low; three; projects; product; shift)
open import ThirteenBinary using (νσν; by-ν; killed)
open import ThirteenAction using (nu; alpha)
open import LowProducts using (ν)
import BetaOne as B
open IsGroupHom

ν-action : GroupHom (A 12) Stable
ν-action = compGroupHom shift (π'∘∙Hom 27 (ν 10))

private
  module X = GroupStr (snd A₇)
  module Y = GroupStr (snd Stable)
  module U = GroupStr (snd (A 18))
  module V = GroupStr (snd (A 12))
  e = fst twenty-ten
  r = fst (Stem.stabilize 10 6)
  E = iterate 19 9 8

  inv-inv = GroupTheory.invInv Stable
  fst-inv : GroupHom Stable Stable
  fst-inv = Y.inv , makeIsGroupHom (λ x y → GroupTheory.invDistr Stable x y
    ∙ π'-comm 26 {A = S₊∙ 15} (Y.inv y) (Y.inv x))

  opaque
    cover : isSurjective E
    cover x = T.map (λ { (v , t) → v , cong (fst r) t ∙ secEq r x }) (stable-ten (invEq r x))

    agree : (k : Fin 4) (i : Fin 2) (j : Fin 3) →
      fst stabilize (fst by-ν (fst e (k , i , j))) ≡ fst stabilize (fst post (fst e (k , i , j)))
    agree k i j = cong (fst stabilize) (nu k i j) ∙ pres· (snd stabilize) _ _
      ∙ cong (Y._· fst stabilize (pos (fst j) ℤ[ A₇ ]· low))
        (homPresℤ· stabilize νσν (pos (fst k)) ∙ cong (pos (fst k) ℤ[ Stable ]·_) killed
          ∙ rUnitℤ· Stable (pos (fst k))) ∙ Y.·IdL _ ∙ cong (fst stabilize) (sym (alpha k i j))

    on-ten : (x : fst (A 10)) → fst stabilize (fst by-ν x) ≡ fst stabilize (fst post x)
    on-ten x = let t = invEq e x in
      cong (fst (compGroupHom by-ν stabilize)) (sym (secEq e x))
      ∙ agree (fst t) (fst (snd t)) (snd (snd t))
      ∙ cong (fst (compGroupHom post stabilize)) (secEq e x)

    on-low : (x : fst (A 10)) → fst stabilize (fst post x) ≡
      fst (π'∘∙Hom 27 (B.α₁ 10)) (fst E x)
    on-low x = Post.natural 19 9 6 (B.α₁ 2) 8 x ∙ change (fst E x)
      where
      at : (k : ℕ) → ∣ Stem.suspend 3 (B.α₁ 0) k ∣₂ ≡ ∣ B.α₁ k ∣₂
      at zero = refl
      at (suc k) = cong (fst (fst (Stem.step 3 k))) (at k) ∙ B.step k
      change : (z : fst (A 18)) →
        fst (π'∘∙Hom 27 (raise 9 6 8 (B.α₁ 2))) z ≡ fst (π'∘∙Hom 27 (B.α₁ 10)) z
      change = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong (ST.map (_∘∙ g)) (sym (cong (fst (iterate 9 6 8)) (at 2)) ∙ at 10)

opaque
  equivalent : (x : fst (A 12)) → fst ν-action x ≡ fst product x
  equivalent x = T.rec (Y.is-set _ _) (λ { (v , t) →
    cong (fst (π'∘∙Hom 27 (ν 10))) (sym t) ∙ sym (Post.natural 19 9 6 (ν 2) 8 v)
    ∙ on-ten v ∙ on-low v ∙ cong (fst (π'∘∙Hom 27 (B.α₁ 10))) t }) (cover (fst shift x))

  at-beta : fst ν-action β₁ ≡ αβ
  at-beta = equivalent β₁

module Axis = Generated Stable αβ 2 three

private
  opaque
    image-low : (x : fst (A 10)) → isInIm Axis.hom (Y.inv (fst stabilize (fst post x)))
    image-low x = let t = invEq e x
                      j = snd (snd t)
                      power = pos (fst j)
                      q = cong (fst post) (sym (secEq e x)) ∙ alpha (fst t) (fst (snd t)) j in
      T.∣ j , sym (cong Y.inv (cong (fst stabilize) q ∙ homPresℤ· stabilize low power
        ∙ cong (power ℤ[ Stable ]·_) projects ∙ sym (homPresℤ· (fst-inv) αβ power))
        ∙ inv-inv (Axis.map j)) ∣₁

opaque
  image : (x : fst (A 12)) → isInIm Axis.hom (fst ν-action x)
  image x = T.rec T.squash₁ (λ { (v , t) →
    subst (isInIm Axis.hom) (cong Y.inv (on-low v ∙ cong (fst (π'∘∙Hom 27 (B.α₁ 10))) t
        ∙ sym (equivalent (V.inv x)) ∙ presinv (snd ν-action) x) ∙ inv-inv _)
      (image-low v) }) (cover (fst shift (V.inv x)))

  bound : isSurjective ν-action → Bound 3 (fst Stable)
  bound onto = finite-cover-bound Axis.map λ y →
    T.rec T.squash₁ (λ { (x , p) → subst (isInIm Axis.hom) p (image x) }) (onto y)

  detect : (x : fst (A 12)) → ¬ (fst ν-action x ≡ Y.1g) → ¬ (αβ ≡ Y.1g)
  detect x nz p = nz (T.rec (Y.is-set _ _) (λ { (j , q) → sym q
    ∙ cong (pos (fst j) ℤ[ Stable ]·_) p ∙ rUnitℤ· Stable (pos (fst j)) }) (image x))

module Complete (onto : isSurjective ν-action) (live : ¬ (αβ ≡ Y.1g)) where
  private
    nonzero : ¬ (Axis.map (1 , tt) ≡ Y.1g)
    nonzero p = live (sym (Y.·IdR αβ) ∙ p)
    module C = Test.For 2 (1 , tt) (1 , tt) tt Axis.hom nonzero nonzero

  chart : GroupEquiv (ℤGroup/ 3) Stable
  chart = C.chart (bound onto)

  marked : fst (fst chart) (1 , tt) ≡ αβ
  marked = Y.·IdR αβ
