{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernarySeparation where

-- A nullhomotopy on the second projective stage leaves exactly
-- one possible obstruction, read on the degree-29 sphere.

open import Cubical.Foundations.Pointed

private module TernaryTopClasses where
  module TopSphere where
      -- A spherical cover detects the top obstruction.
      open import Cubical.Foundations.Prelude hiding (lower)
      open import Cubical.Foundations.Function using (_∘_; idfun)
      open import Cubical.Foundations.Equiv using (isEquiv)
      open import Cubical.Foundations.Isomorphism
      import Cubical.Data.Nat
      open import Cubical.HITs.Sn using (S₊; sphereConnected)
      open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
      import Cubical.HITs.Truncation as Tr
      import Cubical.HITs.Join as J
      open import Cubical.Homotopy.Connected
      open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1; isConnectedKn)
      open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
      open import TernaryMiddle using (module At)
      open At 7 using (K; A; X; j; W)

      Z = J.join W A
      S = S₊ 29

      private
        E = S₊ 9
        L = J.join E E
        swap : {R T : Type₀} (n : Cubical.Data.Nat.ℕ) → isConnectedFun n (J.join-commFun {A = R} {B = T})
        swap n = isEquiv→isConnected _ (isoToIsEquiv J.join-comm) n

        lower : E → A
        lower = j ∘ Tr.∣_∣ₕ

        middle : L → W
        middle = J.join-commFun ∘ J.join→ lower (idfun A) ∘ J.join-commFun ∘ J.join→ lower (idfun E)

        upper : J.join L E → Z
        upper = J.join-commFun ∘ J.join→ lower (idfun W) ∘ J.join-commFun ∘ J.join→ middle (idfun E)

        chart : Iso S (J.join L E)
        chart = compIso (invIso (IsoSphereJoin 19 9)) (J.Iso→joinIso (invIso (IsoSphereJoin 9 9)) idIso)

        abstract
          c : isConnected 10 A
          c = isConnectedPath 10 (isConnectedKn 9) (pt K) (pt K)

          c₁ : isConnectedFun 11 lower
          c₁ = isConnectedComp j Tr.∣_∣ₕ 11 (isEquiv→isConnected j (snd (Kn≃ΩKn+1 {n = 9})) 11)
            (elim.isConnectedPrecompose Tr.∣_∣ₕ 11 (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl))

          c₂ : isConnectedFun 21 middle
          c₂ = isConnectedComp _ _ 21 (swap 21) (isConnectedComp _ _ 21 (joinConnected 11 10 c₁ c)
            (isConnectedComp _ _ 21 (swap 21) (joinConnected 11 10 c₁ (sphereConnected 9))))

          c₃ : isConnectedFun 31 upper
          c₃ = isConnectedComp _ _ 31 (swap 31)
            (isConnectedComp _ _ 31 (joinConnected 11 20 c₁ (connected-join 10 10 c c))
              (isConnectedComp _ _ 31 (swap 31) (joinConnected 21 10 c₂ (sphereConnected 9))))

      test : S → Z
      test = upper ∘ Iso.fun chart

      abstract
        detects : isConnectedFun 30 test
        detects = isConnectedFunSubtr 30 1 test
          (isConnectedComp upper _ 31 c₃ (isEquiv→isConnected _ (isoToIsEquiv chart) 31))

        enough : isConnected 31 (J.join Z A)
        enough = isConnectedSubtr 31 9
          (connected-join 30 10 (connected-join 20 10 (connected-join 10 10 c c) c) c)

  module ThreeTopClasses where
      -- Label a finite list of spherical maps. Equal labels give homotopic maps.
      open import Cubical.Foundations.Prelude hiding (lift)
      open import Cubical.Foundations.Function using (_∘_)
      open import Cubical.Foundations.HLevels using (isPropΠ)
      open import Cubical.Foundations.Isomorphism using (Iso)
      open import Cubical.Foundations.GroupoidLaws using (rUnit)
      open import Cubical.Data.Nat using (ℕ)
      open import Cubical.Data.Fin.Base using (Fin)
      open import Cubical.HITs.Sn using (S₊)
      import Cubical.HITs.SetTruncation as ST
      import Cubical.HITs.PropositionalTruncation as PT
      open import Cubical.Homotopy.Connected
      open import Cubical.Homotopy.Loopspace using (Ω)
      open import Cubical.ZCohomology.Base
      open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; _+ₕ_; coHomGr)
      open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
      open import StemThree.CyclicCoordinateBound using (modulo)
      open import StemThree.MixedCoverSphereDegree using (degree)
      open import StemThree.FiniteFamilyBound using (finite-choice)
      import SyntheticGeometry.Cellular.HomotopyDimension as Dim
      import StemSeven.ThreeResidues as R
      open import HighFirstPower using (Z)
      open import TernaryCartan using (module D)

      private
        S = S₊ 29
        K = coHomK 29
        H = coHom 29 S
        G = coHomGr 29 S
        module A = R.For G (GroupIso→GroupEquiv (degree 28))

        label : (S → K) → Fin 3
        label x = fst (modulo 2) (Iso.fun (fst (degree 28)) ST.∣ x ∣₂)

        module On (T : Pointed₀) (d : K → typ (Ω T)) (red : isConnectedFun 30 d)
          (add : (x y : K) → d (x +ₖ y) ≡ d x ∙ d y)
          (kill : (x : K) → d (x +ₖ (x +ₖ x)) ≡ refl) where
          Y = typ (Ω T)
          abstract
            same : (f g : S → K) → label f ≡ label g → PT.∥ ((x : S) → d (f x) ≡ d (g x)) ∥₁
            same f g e = step (fst r) (snd r)
              where
              r : A.Same ST.∣ f ∣₂ ST.∣ g ∣₂
              r = A.equal ST.∣ f ∣₂ ST.∣ g ∣₂ e
              step : (v : H) → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂ +ₕ (v +ₕ (v +ₕ v)) →
                PT.∥ ((x : S) → d (f x) ≡ d (g x)) ∥₁
              step = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁)) λ u w →
                PT.map (λ p x → cong d (funExt⁻ p x) ∙ add (g x) (u x +ₖ (u x +ₖ u x))
                  ∙ cong (d (g x) ∙_) (kill (u x)) ∙ sym (rUnit (d (g x))))
                  (Iso.fun ST.PathIdTrunc₀Iso w)

            cover : (f : S → Y) → PT.∥ ((x : S) → Σ[ y ∈ K ] d y ≡ f x) ∥₁
            cover f = Dim.sphere 29 (λ x → Σ[ y ∈ K ] d y ≡ f x) (λ x → red (f x))

            labels : (n : ℕ) (f : Fin n → S → Y) →
              PT.∥ Σ[ c ∈ (Fin n → Fin 3) ] ((i j : Fin n) → c i ≡ c j →
                PT.∥ ((x : S) → f i x ≡ f j x) ∥₁) ∥₁
            labels n f = PT.map (λ v →
              (λ i → label (λ x → fst (v i x))) , λ i j p →
              PT.map (λ h x → sym (snd (v i x)) ∙ h x ∙ snd (v j x))
                (same (λ x → fst (v i x)) (λ x → fst (v j x)) p))
              (finite-choice {l = n} (λ i → cover (f i)))

      abstract
        labels : (n : ℕ) (f : Fin n → S → typ (Ω Z)) →
          PT.∥ Σ[ c ∈ (Fin n → Fin 3) ] ((i j : Fin n) → c i ≡ c j →
            PT.∥ ((x : S) → f i x ≡ f j x) ∥₁) ∥₁
        labels = On.labels Z (fst D.D.op) D.connected D.D.add D.D.three

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import StemSeven.OddPlane using (trivial-at)
open import TernaryCoefficientTower using (module Coeff)
open import TernaryCartan using (module C)
import HighFirstPower as Power
import StemSeven.ProjectiveNull as N
import StemSeven.CompareProjective as J
module Classes = TernaryTopClasses
import Cubical.HITs.Join
open Classes.TopSphere

X = coHomK 10
K = coHomK-ptd 10
Y = typ Power.Z
L = typ (Ω Power.Z)
Low : (X → Y) → Type₀
Low f = N.On.At K f refl 2

Labels : {A : Type₀} {n : ℕ} → (Fin n → X → A) → Type₀
Labels {n = n} f = Σ[ c ∈ (Fin n → Fin 3) ] ((i j : Fin n) → c i ≡ c j →
  PT.∥ ((x : X) → f i x ≡ f j x) ∥₁)

module Detect (n : ℕ) (f : Fin n → X → Y) (h : (i : Fin n) → Low (f i)) where
  private
    module A = Coeff C.next
    b = pt K
    z : Z
    z = Cubical.HITs.Join.inr refl
    p : (i : Fin n) → f i b ≡ refl
    p i = h i (b , z)

    a : Fin n → Z → L
    a i t = sym (p i) ∙ h i (b , t)
    u : Fin n → S → L
    u i v = a i (test v)

    abstract
      compare : (i j : Fin n) → ((s : S) → u i s ≡ u j s) → (x : X) → f i x ≡ f j x
      compare i j e = M.finish 3 31 enough (isConnectedSubtr 2 9 (isConnectedKn 9))
        (isOfHLevelPath' 31 A.level _ _) (M.compare 2 refl (p i) (p j) (h i) (h j) eq)
        where
        module M = J.On K (f i) (f j)
        eq : (v : Z) → a i v ≡ a j v
        eq = Iso.inv (elim.isIsoPrecompose test 30 (λ v → (a i v ≡ a j v)
          , isOfHLevelPath' 30 (isOfHLevelPath' 31 A.level refl refl) _ _) detects) e

  abstract
    solve : PT.∥ Labels f ∥₁
    solve = PT.map (λ { (c , control) → c , λ i j e →
      PT.map (compare i j) (control i j e) }) (Classes.ThreeTopClasses.labels n u)

module On (T : Pointed₀) (f g : X → typ (Ω T)) where
  Multiple = ((x : X) → f x ≡ refl) ⊎ (((x : X) → f x ≡ g x) ⊎ ((x : X) → f x ≡ sym (g x)))
  live = ¬ ((x : X) → g x ≡ refl)
  row : Fin 4 → X → typ (Ω T)
  row (0 , _) = f
  row (1 , _) = g
  row (2 , _) x = sym (g x)
  row (3 , _) x = refl
  row (suc (suc (suc (suc _))) , v) = Empty.rec v

  module Proof (triv : (p : typ (Ω T)) → p ≡ sym p → p ≡ refl) (nz : live) where
    private
      collide : (i j : Fin 4) → ¬ i ≡ j → ((x : X) → row i x ≡ row j x) → Multiple
      collide (0 , _) (0 , _) ne h = Empty.rec (ne (toℕ-injective {k = 4} refl))
      collide (0 , _) (1 , _) _ h = inr (inl h)
      collide (0 , _) (2 , _) _ h = inr (inr h)
      collide (0 , _) (3 , _) _ h = inl h
      collide (1 , _) (0 , _) _ h = inr (inl λ x → sym (h x))
      collide (1 , _) (1 , _) ne h = Empty.rec (ne (toℕ-injective {k = 4} refl))
      collide (1 , _) (2 , _) _ h = Empty.rec (nz (λ x → triv (g x) (h x)))
      collide (1 , _) (3 , _) _ h = Empty.rec (nz h)
      collide (2 , _) (0 , _) _ h = inr (inr λ x → sym (h x))
      collide (2 , _) (1 , _) _ h = Empty.rec (nz (λ x → triv (g x) (sym (h x))))
      collide (2 , _) (2 , _) ne h = Empty.rec (ne (toℕ-injective {k = 4} refl))
      collide (2 , _) (3 , _) _ h = Empty.rec (nz (λ x → cong sym (h x)))
      collide (3 , _) (0 , _) _ h = inl λ x → sym (h x)
      collide (3 , _) (1 , _) _ h = Empty.rec (nz (λ x → sym (h x)))
      collide (3 , _) (2 , _) _ h = Empty.rec (nz (λ x → cong sym (sym (h x))))
      collide (3 , _) (3 , _) ne h = Empty.rec (ne (toℕ-injective {k = 4} refl))
      collide (suc (suc (suc (suc _))) , v) _ _ _ = Empty.rec v
      collide _ (suc (suc (suc (suc _))) , v) _ _ = Empty.rec v

    abstract
      solve : Labels row → PT.∥ Multiple ∥₁
      solve (c , h) = let i , j , neq , eq = pigeonhole-special {n = 3} c in
        PT.map (collide i j neq) (h i j eq)

module OnMaps (f g : X → Y) (p : Low f) (q : Low g) where
  module A = On Power.W f g

  private
    low : (i : Fin 4) → Low (A.row i)
    low (0 , _) = p
    low (1 , _) = q
    low (2 , _) w = cong sym (q w)
    low (3 , _) _ = refl
    low (suc (suc (suc (suc _))) , v) = Empty.rec v

  abstract
    multiple : A.live → PT.∥ A.Multiple ∥₁
    multiple nz = PT.rec PT.squash₁ (A.Proof.solve (trivial-at Power.W C.exponent) nz)
      (Detect.solve 4 A.row low)
