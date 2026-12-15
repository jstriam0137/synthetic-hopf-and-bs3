{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddSquare where

-- The square of a stem-seven class is killed by two. Use the self-join before
-- suspending the representative. Interchanging its factors preserves
-- the orientation of S³¹ and reverses the orientation of S¹⁷.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere; invSphere'; invSphere'≡; invSphere²)
open import Cubical.HITs.Sn.Multiplication using (join→Sphere; IsoSphereJoin)
open import Cubical.HITs.Susp using (Susp; north; south; merid; invSusp; suspFun; suspFunComp)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.JamesJoin using (chart; left; natural; natural-left; up)
open import SphereChartSign using (act; module On)
import StableStems.JoinSwap as Swap
import StableStems.ReflectionTorsion as Reflection
import StemSeven.EtaPre as Pre

private
  module Source = Swap.Orientation.Odd 13 112 refl
  module Target = Swap.Orientation.Even 6 32 refl
  module R = Stem 14
  module G = GroupStr (snd (R.G 0))

  A = chart 15 (S₊ 15)
  B = chart 15 (S₊ 8)
  C = left 8 (S₊ 15)
  D = left 8 (S₊ 8)
  middle : S₊ 24 ≃ S₊ 24
  middle = compEquiv (invEquiv B) C
  finish : S₊ 17 ≃ S₊ 17
  finish = compEquiv (invEquiv D) (isoToEquiv (IsoSphereJoin 8 8))

  natural-reflection : {X Y : Type₀} (f : X → Y) (x : Susp X)
    → suspFun f (invSusp x) ≡ invSusp (suspFun f x)
  natural-reflection f north = refl
  natural-reflection f south = refl
  natural-reflection f (merid a i) = refl

  -- The unknown orientations of the two comparison charts cancel.
  Fixed : S₊ 17 → Type₀
  Fixed y = invSphere y ≡ y

  unsigned : (b : Bool) (y : S₊ 17) → Fixed (act 17 b y) → Fixed y
  unsigned false y p = p
  unsigned true y p = sym p ∙ invSphere² 17 y

  module Join (f : S₊ 15 → S₊ 8) where
    g = up 9 f
    h = up 16 f
    first = J.join→ f (idfun (S₊ 15))
    second = J.join→ (idfun (S₊ 8)) f
    square = second ∘ first
    value = join→Sphere 8 8 ∘ square

    natural-swap : (z : J.join (S₊ 15) (S₊ 15))
      → J.join-commFun (square z) ≡ square (J.join-commFun z)
    natural-swap (J.inl x) = refl
    natural-swap (J.inr y) = refl
    natural-swap (J.push x y i) = refl

    abstract
      fixed : (z : J.join (S₊ 15) (S₊ 15)) → Fixed (value z)
      fixed z = let e = IsoSphereJoin 15 15 in
        sym (invSphere'≡ (value z)) ∙ sym (Target.swap (square z))
        ∙ cong (join→Sphere 8 8) (natural-swap z) ∙ cong value
          (sym (Iso.ret e (J.join-commFun z)) ∙ cong (Iso.inv e) (Source.swap z) ∙ Iso.ret e z)

      comparison : (x : S₊ 31)
        → value (invEq A x) ≡ fst finish (g (fst middle (h x)))
      comparison x = let z = invEq A x in cong (join→Sphere 8 8)
        (sym (retEq D (square z)) ∙ cong (invEq D)
          (natural-left 8 f (first z) ∙ cong (g ∘ fst C)
            (sym (retEq B (first z)) ∙ cong (invEq B)
              (natural 15 f z ∙ cong h (secEq A x)))))

    sign : (b : Bool) (x : S₊ 24) → g (act 24 b x) ≡ act 17 b (g x)
    sign false x = refl
    sign true x = natural-reflection (up 8 f) x

    abstract
      invariant : (a b : Bool) → fst finish ≡ act 17 a → fst middle ≡ act 24 b
        → (x : S₊ 31) → Fixed (g (h x))
      invariant a b p q x = unsigned b _ (unsigned a _ (subst Fixed
        (comparison x ∙ funExt⁻ p _ ∙ cong (act 17 a)
          (cong g (funExt⁻ q _) ∙ sign b (h x))) (fixed (invEq A x))))

  abstract
    descend : (x : fst (R.G 0)) → pos 2 ℤ[ R.G 1 ]· fst (fst (R.step 0)) x
      ≡ GroupStr.1g (snd (R.G 1)) → pos 2 ℤ[ R.G 0 ]· x ≡ G.1g
    descend x killed =
      let e = fst (R.step 0)
          hom = GroupEquiv→GroupHom (R.step 0)
      in sym (retEq e _) ∙ cong (invEq e)
        (homPresℤ· hom x (pos 2) ∙ killed ∙ sym (IsGroupHom.pres1 (snd hom))) ∙ retEq e _

-- Comparing the ordinary and pointed suspensions costs only one step
-- of Freudenthal, since the self-join represents the suspended product.
abstract
  twice-representative : (f : S₊ 15 → S₊ 8) (v : R.Representative 0)
    → fst v ≡ up 8 f ∘ up 15 f
    → pos 2 ℤ[ R.G 0 ]· ST.∣ v ∣₂ ≡ G.1g
  twice-representative f v p = T.rec2 (G.is-set _ _)
    (λ { (a , q) (b , r) → descend ST.∣ v ∣₂
      (Reflection.On.twice 29 14 (suspMap 29 v) (pointed (Join.invariant f a b q r))) })
    (On.sign 15 finish) (On.sign 22 middle)
    where
    compare : fst (suspMap 29 v) ≡ up 9 f ∘ up 16 f
    compare = sym (cong fst (Pre.With.to-normal v)) ∙ cong suspFun p
      ∙ suspFunComp (up 8 f) (up 15 f)

    pointed : ((x : S₊ 31) → Fixed (up 9 f (up 16 f x)))
      → fst (suspMap 29 v) ∘ invSphere' ≡ fst (suspMap 29 v)
    pointed fixed = funExt λ x → cong (fst (suspMap 29 v)) (invSphere'≡ x)
      ∙ funExt⁻ compare _ ∙ cong (up 9 f) (natural-reflection (up 15 f) x)
      ∙ natural-reflection (up 8 f) _ ∙ fixed x ∙ sym (funExt⁻ compare x)
