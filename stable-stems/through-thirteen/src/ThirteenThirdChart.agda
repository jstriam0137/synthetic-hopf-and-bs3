{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenThirdChart where

-- Joint detection by the James invariant and stabilization.
-- Use the two marked elements as an explicit inverse to the tests.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; makeIsGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send)
open import AlphaBetaRise using (module ThreeAxis; product; three; up; stable)
open import ThirteenSeven using (stabilize)
open import ThirteenJames using (Stable)
open import ThirteenComplete using (C₃; module Base)
open import TwoValueRetraction using (C₂)
open import JamesMuAxis using (G)
open import JamesMuPoint using (x)
import JamesMuPoint as X
import ThirteenJamesBit as J
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Foundations.Isomorphism using (iso)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; GroupIso→GroupEquiv)
import ThirteenThirdDetection as Detection
open IsGroupHom

private
  module A = GroupStr (snd G)
  module B = GroupStr (snd Stable)
  module C = GroupStr (snd C₂)
  module D = GroupStr (snd C₃)
  module U = GroupTheory Stable
  negative : GroupHom Stable Stable
  negative = B.inv , makeIsGroupHom (λ a b → U.invDistr a b ∙ π'-comm 26 {A = S₊∙ 15} _ _)
  convert = compGroupHom negative (GroupEquiv→GroupHom (invGroupEquiv Base.chart))

P = DirProd C₂ C₃
rise = compGroupHom up stabilize
odd = compGroupHom rise convert

abstract
  odd-mark : fst odd product ≡ (1 , tt)
  odd-mark = cong (invEq (fst Base.chart))
    (cong B.inv stable ∙ U.invInv _ ∙ sym Base.marked) ∙ retEq (fst Base.chart) (1 , tt)

  even-zero : isInKer odd x
  even-zero = cong (fst convert) X.stable ∙ pres1 (snd convert)

  odd-zero : isInKer J.read product
  odd-zero = cancel (fst J.read product)
    ∙ send {n = 3} J.read product three
    where
    cancel : (i : fst C₂) → i ≡ pos 3 ℤ[ C₂ ]· i
    cancel (0 , _) = refl
    cancel (1 , _) = refl
    cancel (suc (suc n) , ())

private
  axis = J.Axis.hom
  other = ThreeAxis.hom
  r = compGroupHom other odd
  s = compGroupHom axis odd
  t = compGroupHom other J.read
  a : fst C₃
  a = 1 , tt

  abstract
    right : (j : fst C₃) → fst r j ≡ j
    right (0 , _) = pres1 (snd r)
    right (1 , _) = cong (fst odd) (A.·IdR product) ∙ odd-mark
    right (2 , _) = pres· (snd r) a a ∙ cong₂ D._·_ one one
      where
      one : fst r a ≡ a
      one = cong (fst odd) (A.·IdR product) ∙ odd-mark
    right (suc (suc (suc n)) , ())

    left-zero : (i : fst C₂) → isInKer s i
    left-zero (0 , _) = pres1 (snd s)
    left-zero (1 , _) = cong (fst odd) (A.·IdR x) ∙ even-zero
    left-zero (suc (suc n) , ())

    right-zero : (j : fst C₃) → isInKer t j
    right-zero (0 , _) = pres1 (snd t)
    right-zero (1 , _) = cong (fst J.read) (A.·IdR product) ∙ odd-zero
    right-zero (2 , _) = pres· (snd t) a a ∙ cong₂ C._·_ zero zero
      where
      zero : isInKer t a
      zero = cong (fst J.read) (A.·IdR product) ∙ odd-zero
    right-zero (suc (suc (suc n)) , ())


  test : GroupHom G P
  fst test u = fst J.read u , fst odd u
  snd test = makeIsGroupHom λ u v → ≡-× (pres· (snd J.read) u v) (pres· (snd odd) u v)

  assemble : fst P → fst G
  assemble (i , j) = fst axis i A.· fst other j

  abstract
    injective : isInjective test
    injective v z = Detection.detect v (cong fst z)
      (sym (U.invInv _) ∙ cong B.inv
        (sym (secEq (fst Base.chart) (B.inv (fst rise v)))
          ∙ cong (fst (fst Base.chart)) (cong snd z)
          ∙ pres1 (snd Base.chart)) ∙ U.inv1g)

    section : (u : fst P) → fst test (assemble u) ≡ u
    section (i , j) = ≡-×
      (pres· (snd J.read) (fst axis i) (fst other j) ∙ cong₂ C._·_ (J.section i) (right-zero j) ∙ C.·IdR i)
      (pres· (snd odd) (fst axis i) (fst other j) ∙ cong₂ D._·_ (left-zero i) (right j) ∙ D.·IdL j)

    retract : (v : fst G) → assemble (fst test v) ≡ v
    retract v = isInjective→isMono test injective {assemble (fst test v)} {v} (section (fst test v))

sixteen-three : GroupEquiv P G
sixteen-three = invGroupEquiv (GroupIso→GroupEquiv (iso (fst test) assemble section retract , snd test))

abstract
  first : fst (fst sixteen-three) ((1 , tt) , (0 , tt)) ≡ x
  first = A.·IdR _ ∙ A.·IdR x

  second : fst (fst sixteen-three) ((0 , tt) , (1 , tt)) ≡ product
  second = A.·IdL _ ∙ A.·IdR product
