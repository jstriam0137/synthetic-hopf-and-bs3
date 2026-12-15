{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (Bool; false; true; not; _⊕_)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; invSphere; invSphere'≡; invSphere²; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (join→Sphere; IsoSphereJoin)
open import Cubical.HITs.Susp using (Susp; north; south; merid; invSusp; suspFun; Susp∙)
import Cubical.HITs.Join as Join
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
import StableStems.JoinSwap as Swap
open import StemSeven.JamesJoin using (chart; up; Suspⁿ) renaming (natural to chart-law)
open import SphereChartSign using (act) renaming (module On to Orientation)
open import SuspendedClasses using (S; up∙; pointed; conn; cone)

-- The two relevant sphere components of the action of a map S¹¹ → S⁸
-- have opposite orientations. The same change of coordinates on S²⁰
-- occurs once on the source and once on the target. Its sign can be
-- left undetermined since the two self-join swaps have opposite signs.
private
  module Odd = Swap.Orientation.Odd 9 60 refl
  module Even = Swap.Orientation.Even 6 32 refl

  -- Reverse the order of the two sphere charts.
  change : (m n : ℕ) → Suspⁿ (suc m) (S₊ n) ≃ Suspⁿ (suc n) (S₊ m)
  change m n = compEquiv (invEquiv (chart m (S₊ n)))
    (compEquiv (isoToEquiv Join.join-comm) (chart n (S₊ m)))

  change-law : (m n : ℕ) (z : Join.join (S₊ m) (S₊ n)) →
    fst (chart n (S₊ m)) z ≡ fst (change m n) (fst (chart m (S₊ n)) (Join.join-commFun z))
  change-law m n z = cong (fst (chart n (S₊ m))) (sym (Join.join-commFun² z)
    ∙ cong Join.join-commFun (sym (retEq (chart m (S₊ n)) (Join.join-commFun z))))

  reflection : {X Y : Type₀} (f : X → Y) (x : Susp X) →
    invSusp (suspFun f x) ≡ suspFun f (invSusp x)
  reflection f north = refl
  reflection f south = refl
  reflection f (merid a i) = refl

  commute : (b : Bool) (x : S₊ 17) → act 17 b (invSphere x) ≡ invSphere (act 17 b x)
  commute false x = refl
  commute true x = refl

  add : (n : ℕ) (a b : Bool) (x : S₊ n) → act n a (act n b x) ≡ act n (a ⊕ b) x
  add n false b x = refl
  add n true false x = refl
  add n true true x = invSphere² n x

  -- Change from the multiplication chart, in which the swap was proved,
  -- to the natural chart used to define the action.
  even-chart : S₊ 17 ≃ S₊ 17
  even-chart = compEquiv (invEquiv (isoToEquiv (IsoSphereJoin 8 8))) (chart 8 (S₊ 8))

  abstract
    even : (a : Bool) → fst even-chart ≡ act 17 a →
      (z : Join.join (S₊ 8) (S₊ 8)) →
      fst (chart 8 (S₊ 8)) z ≡ invSphere (fst (chart 8 (S₊ 8)) (Join.join-commFun z))
    even a p z = compare z ∙ cong (act 17 a)
      (cong (join→Sphere 8 8) (sym (Join.join-commFun² z))
        ∙ Even.swap (Join.join-commFun z) ∙ invSphere'≡ (join→Sphere 8 8 (Join.join-commFun z)))
      ∙ commute a _ ∙ cong invSphere (sym (compare (Join.join-commFun z)))
      where
      compare : (w : Join.join (S₊ 8) (S₊ 8)) →
        fst (chart 8 (S₊ 8)) w ≡ act 17 a (join→Sphere 8 8 w)
      compare w = cong (fst (chart 8 (S₊ 8))) (sym (Iso.ret (IsoSphereJoin 8 8) w))
        ∙ funExt⁻ p _

    odd : (z : Join.join (S₊ 11) (S₊ 11)) →
      fst (chart 11 (S₊ 11)) (Join.join-commFun z) ≡ fst (chart 11 (S₊ 11)) z
    odd z = cong (fst (chart 11 (S₊ 11)))
      (sym (Iso.ret e (Join.join-commFun z)) ∙ cong (Iso.inv e) (Odd.swap z) ∙ Iso.ret e z)
      where
      e : Iso (Join.join (S₊ 11) (S₊ 11)) (S₊ 23)
      e = IsoSphereJoin 11 11

module Action (ν : S₊ 11 → S₊ 8) where
  private
    j : {X : Type₀} → Join.join X (S₊ 11) → Join.join X (S₊ 8)
    j = Join.join→ (idfun _) ν

    interchange : {X Y : Type₀} (f : X → Y) (z : Join.join X (S₊ 11)) →
      j (Join.join→ f (idfun _) z) ≡ Join.join→ f (idfun _) (j z)
    interchange f (Join.inl x) = refl
    interchange f (Join.inr y) = refl
    interchange f (Join.push x y i) = refl

    swap : {X : Type₀} (z : Join.join X (S₊ 11)) →
      Join.join-commFun (j z) ≡ Join.join→ ν (idfun _) (Join.join-commFun z)
    swap (Join.inl x) = refl
    swap (Join.inr y) = refl
    swap (Join.push x y i) = refl

    flip : (n : ℕ) (z : Join.join (S₊ n) (S₊ 11)) →
      fst (chart n (S₊ 8)) (Join.join-commFun (j z))
      ≡ up (suc n) ν (fst (chart n (S₊ 11)) (Join.join-commFun z))
    flip n z = cong (fst (chart n (S₊ 8))) (swap z) ∙ chart-law n ν (Join.join-commFun z)

  A : (X : Type₀) → Suspⁿ 12 X → Suspⁿ 9 X
  A X = fst (chart 8 X) ∘ j ∘ invEq (chart 11 X)

  abstract
    natural : {X Y : Type₀} (f : X → Y) → A Y ∘ up 12 f ≡ up 9 f ∘ A X
    natural {X} {Y} f = funExt λ x → let z = invEq (chart 11 X) x in
      cong (fst (chart 8 Y) ∘ j)
        (cong (invEq (chart 11 Y)) (sym (chart-law 11 f z ∙ cong (up 12 f) (secEq (chart 11 X) x)))
          ∙ retEq (chart 11 Y) (Join.join→ f (idfun _) z))
      ∙ cong (fst (chart 8 Y)) (interchange f z) ∙ chart-law 8 f (j z)

  private
    -- S⁶ needs only an unspecified orientation. At S⁸ and S¹¹ we
    -- keep track of the same sign on the mixed join S⁸ * S¹¹.
    six-law : (a b : Bool) → fst (change 6 8) ≡ act 15 a → fst (change 11 6) ≡ act 18 b →
      A (S₊ 6) ≡ up 7 ν ∘ act 18 (a ⊕ b)
    six-law a b p q = funExt λ x → let z = invEq (chart 11 (S₊ 6)) x in
      change-law 6 8 (j z) ∙ funExt⁻ p _
      ∙ cong (act 15 a) (flip 6 z ∙ cong (up 7 ν) (funExt⁻ q x))
      ∙ step a (act 18 b x) ∙ cong (up 7 ν) (add 18 a b x)
      where
      step : (c : Bool) (x : S₊ 18) → act 15 c (up 7 ν x) ≡ up 7 ν (act 18 c x)
      step false x = refl
      step true x = reflection (up 6 ν) x

    eight-law : (a b : Bool) → fst even-chart ≡ act 17 a → fst (change 11 8) ≡ act 20 b →
      A (S₊ 8) ≡ up 9 ν ∘ act 20 (not b)
    eight-law a b p q = funExt λ x → let z = invEq (chart 11 (S₊ 8)) x in
      even a p (j z) ∙ cong invSphere (flip 8 z ∙ cong (up 9 ν) (funExt⁻ q x))
      ∙ reflection (up 8 ν) (act 20 b x) ∙ cong (up 9 ν) (add 20 true b x)

    eleven-law : (b : Bool) → fst (change 11 8) ≡ act 20 b →
      A (S₊ 11) ≡ up 12 ν ∘ act 23 (not (not b))
    eleven-law b p = funExt λ x → let z = invEq (chart 11 (S₊ 11)) x in
      change-law 11 8 (j z) ∙ funExt⁻ p _
      ∙ cong (act 20 b) (flip 11 z ∙ cong (up 12 ν) (odd z ∙ secEq (chart 11 (S₊ 11)) x))
      ∙ step b x
      where
      step : (c : Bool) (x : S₊ 23) → act 20 c (up 12 ν x) ≡ up 12 ν (act 23 (not (not c)) x)
      step false x = refl
      step true x = reflection (up 11 ν) x

  Signs : Type₀
  Signs = Σ[ b ∈ Bool ] Σ[ s ∈ Bool ]
    ((A (S₊ 6) ≡ up 7 ν ∘ act 18 b) × (A (S₊ 8) ≡ up 9 ν ∘ act 20 s)
      × (A (S₊ 11) ≡ up 12 ν ∘ act 23 (not s)))

  abstract
    signs : PT.∥ Signs ∥₁
    signs = PT.map2 (λ { ((a , p) , (b , q)) ((c , r) , (d , t)) →
      (a ⊕ b) , not d , six-law a b p q , eight-law c d r t , eleven-law d t })
      (PT.map2 _,_ (Orientation.sign 13 (change 6 8)) (Orientation.sign 16 (change 11 6)))
      (PT.map2 _,_ (Orientation.sign 15 even-chart) (Orientation.sign 18 (change 11 8)))

-- Compare the join action with the bottom-cell extension, retaining
-- the relative sign of the top and coextension spheres.
sign : (G : Group₀) → Bool → fst G → fst G
sign G false x = x
sign G true x = GroupStr.inv (snd G) x

private
  reflect : (X : Pointed₀) → Bool → S 1 X →∙ S 1 X
  reflect X false = idfun∙ _
  reflect X true = invSusp , sym (merid (pt X))

  -- In these formulas the independence of pointed paths is only used
  -- after taking homotopy classes.
  reflect-sphere : (n : ℕ) (b : Bool) → fst (reflect (S₊∙ (suc n)) b) ≡ act (suc (suc n)) b
  reflect-sphere n false = refl
  reflect-sphere n true = refl

  abstract
    signed : {X : Pointed₀} → isConnected 3 (typ X) → (n : ℕ) (b : Bool)
      (f g : S₊∙ (suc (suc n)) →∙ X) → fst f ≡ fst g ∘ act (suc (suc n)) b →
      ∣ f ∣₂ ≡ sign (π'Gr (suc n) X) b ∣ g ∣₂
    signed c n false f g p = pointed c f g p
    signed c n true f g p = pointed c f (-Π g) (p ∙ sym (funExt eq))
      where
      eq : (x : S₊ (suc (suc n))) → fst (-Π g) x ≡ fst g (act (suc (suc n)) true x)
      eq north = cong (fst g) (invSphere'≡ north)
      eq south = refl
      eq (merid a i) = cong (fst g) (invSphere'≡ (merid a i))

    comm : {X Y : Pointed₀} (b : Bool) (f : typ X → typ Y) →
      fst (reflect Y b) ∘ suspFun f ≡ suspFun f ∘ fst (reflect X b)
    comm false f = refl
    comm true f = funExt λ { north → refl ; south → refl ; (merid a i) → refl }

  -- A nullhomotopy after at least one suspension ends at the north pole.
  suspend-null : {X Y Z : Type₀} (f : X → Y) (g : Y → Z) (z : Z)
    → ((x : X) → g (f x) ≡ z) → (w : Susp X) → suspFun g (suspFun f w) ≡ north
  suspend-null f g z p north = refl ∙ refl
  suspend-null f g z p south = refl ∙ sym (merid z)
  suspend-null f g z p (merid a i) =
    cong (λ y → merid y i) (p a) ∙ (λ k → merid z (i ∧ ~ k))

  null-up : {X Y Z : Type₀} (f : X → Y) (g : Y → Z) (z : Z)
    → ((x : X) → g (f x) ≡ z) → (k : ℕ) →
      (w : Suspⁿ (suc k) X) → up (suc k) g (up (suc k) f w) ≡ north
  null-up f g z p zero = suspend-null f g z p
  null-up f g z p (suc k) = suspend-null (up (suc k) f) (up (suc k) g) north (null-up f g z p k)

module On (η : S₊∙ 7 →∙ S₊∙ 6) (ν : S₊∙ 11 →∙ S₊∙ 8)
  (v : S₊∙ 11 →∙ PointedArrow.Cofiber η) (F : S 12 (PointedArrow.Cofiber η) →∙ S₊∙ 15) where

  B = PointedArrow.Cofiber η
  i = PointedArrow.quotient η
  q = connecting∙ (fst η)
  Z = S 9 B
  u = up∙ 9 q
  L₀ = up∙ 9 i ∘∙ F
  X = ∣ up∙ 9 v ∘∙ up∙ 12 ν ∣₂
  Y = ∣ L₀ ∘∙ up∙ 12 v ∣₂

  Data : Type₀
  Data = Σ[ A ∈ (S 12 B →∙ Z) ] Σ[ L ∈ (S 12 B →∙ Z) ] Σ[ f ∈ (S₊∙ 20 →∙ S₊∙ 17) ]
    Σ[ b ∈ Bool ] Σ[ s ∈ Bool ]
    ((∣ A ∘∙ up∙ 12 i ∣₂ ≡ ∣ L ∘∙ up∙ 12 i ∣₂)
    × (∣ u ∘∙ L ∣₂ ≡ ∣ const∙ _ _ ∣₂)
    × (∣ u ∘∙ A ∣₂ ≡ ∣ f ∘∙ up∙ 12 q ∣₂)
    × (∣ f ∣₂ ≡ sign (π'Gr 19 (S₊∙ 17)) s ∣ up∙ 9 ν ∣₂)
    × (∣ A ∘∙ up∙ 12 v ∣₂ ≡ sign (π'Gr 22 Z) (not s) X)
    × (∣ L ∘∙ up∙ 12 v ∣₂ ≡ sign (π'Gr 22 Z) b Y))

  private
    module J = Action (fst ν)
    c : isConnected 3 (typ Z)
    c = isConnectedSubtr 3 13 (conn {B} 7 9 (cone η))

    d : isConnected 3 (S₊ 17)
    d = isConnectedSubtr 3 15 (sphereConnected 17)

    module Choices (a : J.A (typ B) (pt (S 12 B)) ≡ pt Z) (b s : Bool)
      (bottom-sign : J.A (S₊ 6) ≡ up 7 (fst ν) ∘ act 18 b)
      (top-sign : J.A (S₊ 8) ≡ up 9 (fst ν) ∘ act 20 s)
      (lift-sign : J.A (S₊ 11) ≡ up 12 (fst ν) ∘ act 23 (not s)) where
      A : S 12 B →∙ Z
      A = J.A (typ B) , a
      L : S 12 B →∙ Z
      L = L₀ ∘∙ reflect (S 11 B) b
      f : S₊∙ 20 →∙ S₊∙ 17
      f = up∙ 9 ν ∘∙ reflect (S₊∙ 19) s

      abstract
        agree : ∣ F ∘∙ up∙ 12 i ∣₂ ≡ ∣ up∙ 7 ν ∣₂ → ∣ A ∘∙ up∙ 12 i ∣₂ ≡ ∣ L ∘∙ up∙ 12 i ∣₂
        agree p = PT.rec (ST.squash₂ _ _) (λ r → pointed c _ _
          (J.natural (fst i) ∙ cong (up 9 (fst i) ∘_) bottom-sign
            ∙ cong (λ m → up 9 (fst i) ∘ fst m ∘ act 18 b) (sym r)
            ∙ cong (fst L₀ ∘_) (sym shift))) (Iso.fun ST.PathIdTrunc₀Iso p)
          where
          shift : fst (reflect (S 11 B) b) ∘ up 12 (fst i) ≡ up 12 (fst i) ∘ act 18 b
          shift = comm {S₊∙ 17} {S 11 B} b (up 11 (fst i))
            ∙ cong (up 12 (fst i) ∘_) (reflect-sphere 16 b)

        kill : ∣ u ∘∙ L ∣₂ ≡ ∣ const∙ _ _ ∣₂
        kill = cong ∣_∣₂ (constantPointed≡ (u ∘∙ L) (funExt λ x →
          null-up (fst i) (fst q) south (λ _ → refl) 8 (fst F (fst (reflect (S 11 B) b) x))))

        top : ∣ u ∘∙ A ∣₂ ≡ ∣ f ∘∙ up∙ 12 q ∣₂
        top = pointed d _ _ (sym (J.natural (fst q))
          ∙ cong (_∘ up 12 (fst q)) top-sign ∙ cong (λ m → m ∘ up 12 (fst q)) adjust)
          where
          adjust : up 9 (fst ν) ∘ act 20 s ≡ fst f
          adjust = cong (up 9 (fst ν) ∘_) (sym (reflect-sphere 18 s))

        f-sign : ∣ f ∣₂ ≡ sign (π'Gr 19 (S₊∙ 17)) s ∣ up∙ 9 ν ∣₂
        f-sign = signed d 18 s f (up∙ 9 ν) (cong (up 9 (fst ν) ∘_) (reflect-sphere 18 s))

        A-sign : ∣ A ∘∙ up∙ 12 v ∣₂ ≡ sign (π'Gr 22 Z) (not s) X
        A-sign = signed c 21 (not s) (A ∘∙ up∙ 12 v) (up∙ 9 v ∘∙ up∙ 12 ν)
          (J.natural (fst v) ∙ cong (up 9 (fst v) ∘_) lift-sign)

        L-sign : ∣ L ∘∙ up∙ 12 v ∣₂ ≡ sign (π'Gr 22 Z) b Y
        L-sign = signed c 21 b (L ∘∙ up∙ 12 v) (L₀ ∘∙ up∙ 12 v)
          (cong (fst L₀ ∘_) (comm {S₊∙ 22} {S 11 B} b (up 11 (fst v))
            ∙ cong (up 12 (fst v) ∘_) (reflect-sphere 21 b)))

      combine : ∣ F ∘∙ up∙ 12 i ∣₂ ≡ ∣ up∙ 7 ν ∣₂ → Data
      combine p = A , L , f , b , s , agree p , kill , top , f-sign , A-sign , L-sign

  abstract
    compare : ∣ F ∘∙ up∙ 12 i ∣₂ ≡ ∣ up∙ 7 ν ∣₂ → PT.∥ Data ∥₁
    compare p = PT.map2 (λ { a (b , s , r , t , d') → Choices.combine a b s r t d' p })
      (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedPath 1 (isConnectedSubtr 2 1 c)
        (J.A (typ B) (pt (S 12 B))) (pt Z)))) J.signs
