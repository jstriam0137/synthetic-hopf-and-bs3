{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SpectrumCharts where

-- For a stem s, parameter k gives the number of retained stems above s.
-- In particular, setting k = 7 − s reads all eight groups in one spectrum.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (idfun∙; _∘∙_)
open import Cubical.Foundations.Equiv using (invEq; retEq; equivEq)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; GroupEquiv≡)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (identity-has-degree-one)
open import SuspendedEtaChain using (η₃)
open import StableSecond using (eta-square-map)
open import StableStems.Third using (generator)
open import StableStems.SeventhRange using (projection)
import StableStemsThroughSeven as S
import StemSeven.Stable as Previous
import MarkedSeventh
open import SphereSections public

G : ℕ → ℕ → Group₀
G s k = πˢ s (sphere≤ (k + s))

class : (s k : ℕ) → Stem.Representative s 0 → fst (G s k)
class s k f = fst (fst (from-base s k)) ∣ f ∣₂

-- In degree zero mark the stable identity by the identity of the 2-sphere.
zeroth : (k : ℕ) → GroupEquiv ℤGroup (G 0 k)
zeroth k = compGroupEquiv (invGroupEquiv (S.zeroth 0)) (from-base 0 k)

first : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (G 1 k)
first k = compGroupEquiv (S.first 0) (from-base 1 k)

second : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (G 2 k)
second k = compGroupEquiv (S.second-stem 0) (from-base 2 k)

third : (k : ℕ) → GroupEquiv (ℤGroup/ 24) (G 3 k)
third k = compGroupEquiv (S.third-stem 0) (from-base 3 k)

fourth : (k : ℕ) → isContr (fst (G 4 k))
fourth k = isOfHLevelRespectEquiv 0 (fst (from-base 4 k)) (S.fourth-stem 0)

fifth : (k : ℕ) → isContr (fst (G 5 k))
fifth k = isOfHLevelRespectEquiv 0 (fst (from-base 5 k)) (S.fifth-stem 0)

sixth : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (G 6 k)
sixth k = compGroupEquiv (S.sixth-stem 0) (from-base 6 k)

seventh : (k : ℕ) → GroupEquiv (ℤGroup/ 240) (G 7 k)
seventh k = compGroupEquiv (S.seventh-stem 0) (from-base 7 k)

abstract
  zeroth-at-one : (k : ℕ) → fst (fst (zeroth k)) (pos 1) ≡ class 0 k (idfun∙ (S₊∙ 2))
  zeroth-at-one k = cong (fst (fst (from-base 0 k)))
    (cong (invEq (fst (S.zeroth 0))) (sym (identity-has-degree-one 0))
     ∙ retEq (fst (S.zeroth 0)) ∣ idfun∙ (S₊∙ 2) ∣₂)

  first-at-one : (k : ℕ) → fst (fst (first k)) (1 , tt) ≡ class 1 k η₃
  first-at-one k = cong (fst (fst (from-base 1 k))) (S.first-at-one 0)

  second-at-one : (k : ℕ) → fst (fst (second k)) (1 , tt) ≡ class 2 k (eta-square-map 0)
  second-at-one k = cong (fst (fst (from-base 2 k))) (S.second-stem-at-one 0)

  third-at-one : (k : ℕ) → fst (fst (third k)) (1 , tt) ≡ class 3 k (generator 0)
  third-at-one k = cong (fst (fst (from-base 3 k))) (S.third-stem-at-one 0)

  sixth-at-one : (k : ℕ) → fst (fst (sixth k)) (1 , tt) ≡ class 6 k S.ν²
  sixth-at-one k = cong (fst (fst (from-base 6 k))) (S.sixth-stem-at-one 0)

  seventh-at-one : (k : ℕ) → fst (fst (seventh k)) (1 , tt) ≡ class 7 k (projection 0)
  seventh-at-one k = cong (fst (fst (from-base 7 k))) (S.seventh-stem-at-one 0)

-- The new comparison gives exactly the class of the previously marked
-- octonionic fibration, even when read one level below the stable sphere.
private
  module Seven = Compare 7 7 (0 , refl)

  at-seven : from-stem 7 0 ≡ Seven.bridge
  at-seven = substRefl {B = λ n → GroupEquiv (π'Gr (1 + n) (S₊∙ 9)) (G 7 0)}
    Seven.bridge

  same-read : Seven.read ≡ Previous.read₈ Previous.sphere≤7
  same-read = substRefl {B = λ X → GroupEquiv (G 7 0) (π'Gr 14 X)}
    (Read.as-maps (sphere≤ 7) 7 7)
    ∙ GroupEquiv≡ (equivEq refl)

abstract
  marked-σ : fst (fst (seventh 0)) (1 , tt) ≡ S.σ
  marked-σ = seventh-at-one 0
    ∙ from-base-on-representative 7 0 (projection 0)
    ∙ cong (λ e → fst (fst e) ∣ projection 0 ∣₂) at-seven
    ∙ Seven.on-suspension MarkedSeventh.projection
    ∙ cong (λ e → fst (fst (invGroupEquiv e))
        ∣ Seven.lower-unit ∘∙ MarkedSeventh.projection ∣₂) same-read

-- Products are classes of explicit composites of maps between spheres.
-- Transport each equation into any section retaining the total degree.
module Products where
  import LowProducts as P
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

  image : (s k : ℕ) → fst (Stem.G s 0) → fst (G s k)
  image s k = fst (fst (from-base s k))

  zero-class : (s k : ℕ) → fst (G s k)
  zero-class s k = GroupStr.1g (snd (G s k))

  private
    vanishes : (s k : ℕ) {x : fst (Stem.G s 0)} → x ≡ GroupStr.1g (snd (Stem.G s 0))
      → image s k x ≡ zero-class s k
    vanishes s k p = cong (image s k) p ∙ IsGroupHom.pres1 (snd (from-base s k))

    cube : (k : ℕ) {x : fst (Stem.G 3 0)}
      → x ≡ pos 12 ℤ[ Stem.G 3 0 ]· ∣ generator 0 ∣₂
      → image 3 k x ≡ pos 12 ℤ[ G 3 k ]· class 3 k (generator 0)
    cube k p = cong (image 3 k) p
      ∙ homPresℤ· (GroupEquiv→GroupHom (from-base 3 k)) ∣ generator 0 ∣₂ (pos 12)

  abstract
    η·η : (k : ℕ) → image 2 k (P.ηη.at 0) ≡ class 2 k (eta-square-map 0)
    η·η k = cong (image 2 k) (P.η·η 0)

    η·η² : (k : ℕ) → image 3 k (P.ηη².at 0) ≡ pos 12 ℤ[ G 3 k ]· class 3 k (generator 0)
    η·η² k = cube k (P.η·η² 0)

    η²·η : (k : ℕ) → image 3 k (P.η²η.at 0) ≡ pos 12 ℤ[ G 3 k ]· class 3 k (generator 0)
    η²·η k = cube k (P.η²·η 0)

    η·ν : (k : ℕ) → image 4 k (P.ην.at 0) ≡ zero-class 4 k
    η·ν k = vanishes 4 k (P.η·ν 0)

    ν·η : (k : ℕ) → image 4 k (P.νη.at 0) ≡ zero-class 4 k
    ν·η k = vanishes 4 k (P.ν·η 0)

    η²·η² : (k : ℕ) → image 4 k (P.η²η².at 0) ≡ zero-class 4 k
    η²·η² k = vanishes 4 k (P.η²·η² 0)

    η²·ν : (k : ℕ) → image 5 k (P.η²ν.at 0) ≡ zero-class 5 k
    η²·ν k = vanishes 5 k (P.η²·ν 0)

    ν·η² : (k : ℕ) → image 5 k (P.νη².at 0) ≡ zero-class 5 k
    ν·η² k = vanishes 5 k (P.ν·η² 0)

    ν·ν : (k : ℕ) → image 6 k (P.νν.at 0) ≡ class 6 k S.ν²
    ν·ν k = cong (image 6 k) (P.ν·ν 0)

    η·ν² : (k : ℕ) → image 7 k (P.ην².at 0) ≡ zero-class 7 k
    η·ν² k = vanishes 7 k (P.η·ν² 0)

    ν²·η : (k : ℕ) → image 7 k (P.ν²η.at 0) ≡ zero-class 7 k
    ν²·η k = vanishes 7 k (P.ν²·η 0)


