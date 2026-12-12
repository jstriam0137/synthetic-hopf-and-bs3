{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddPair where

open import Cubical.Foundations.Pointed

private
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
    open import StemSeven.MiddleEven using (K; A; X; j; W)

    Z = J.join W A
    S = S₊ 11

    private
      E = S₊ 3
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
      chart = compIso (invIso (IsoSphereJoin 7 3)) (J.Iso→joinIso (invIso (IsoSphereJoin 3 3)) idIso)

      abstract
        c : isConnected 4 A
        c = isConnectedPath 4 (isConnectedKn 3) (pt K) (pt K)

        c₁ : isConnectedFun 5 lower
        c₁ = isConnectedComp j Tr.∣_∣ₕ 5 (isEquiv→isConnected j (snd (Kn≃ΩKn+1 {n = 3})) 5)
          (elim.isConnectedPrecompose Tr.∣_∣ₕ 5 (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl))

        c₂ : isConnectedFun 9 middle
        c₂ = isConnectedComp _ _ 9 (swap 9) (isConnectedComp _ _ 9 (joinConnected 5 4 c₁ c)
          (isConnectedComp _ _ 9 (swap 9) (joinConnected 5 4 c₁ (sphereConnected 3))))

        c₃ : isConnectedFun 13 upper
        c₃ = isConnectedComp _ _ 13 (swap 13)
          (isConnectedComp _ _ 13 (joinConnected 5 8 c₁ (connected-join 4 4 c c))
            (isConnectedComp _ _ 13 (swap 13) (joinConnected 9 4 c₂ (sphereConnected 3))))

    test : S → Z
    test = upper ∘ Iso.fun chart

    abstract
      detects : isConnectedFun 12 test
      detects = isConnectedFunSubtr 12 1 test
        (isConnectedComp upper _ 13 c₃ (isEquiv→isConnected _ (isoToIsEquiv chart) 13))

      enough : isConnected 13 (J.join Z A)
      enough = isConnectedSubtr 13 3
        (connected-join 12 4 (connected-join 8 4 (connected-join 4 4 c c) c) c)

private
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
    open import StemSeven.PowerCoefficients
    open import StemSeven.OddPlane using (reduce₁₁)

    private
      S = S₊ 11
      K = coHomK 11
      H = coHom 11 S
      G = coHomGr 11 S
      module A = R.For G (GroupIso→GroupEquiv (degree 10))

      label : (S → K) → Fin 3
      label x = fst (modulo 2) (Iso.fun (fst (degree 10)) ST.∣ x ∣₂)

      module On (T : Pointed₀) (d : K → typ (Ω T)) (red : isConnectedFun 12 d)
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
          cover f = Dim.sphere 11 (λ x → Σ[ y ∈ K ] d y ≡ f x) (λ x → red (f x))

          labels : (n : ℕ) (f : Fin n → S → Y) →
            PT.∥ Σ[ c ∈ (Fin n → Fin 3) ] ((i j : Fin n) → c i ≡ c j →
              PT.∥ ((x : S) → f i x ≡ f j x) ∥₁) ∥₁
          labels n f = PT.map (λ v →
            (λ i → label (λ x → fst (v i x))) , λ i j p →
            PT.map (λ h x → sym (snd (v i x)) ∙ h x ∙ snd (v j x))
              (same (λ x → fst (v i x)) (λ x → fst (v j x)) p))
            (finite-choice {l = n} (λ i → cover (f i)))

    abstract
      labels : (n : ℕ) (f : Fin n → S → typ T₁₁) →
        PT.∥ Σ[ c ∈ (Fin n → Fin 3) ] ((i j : Fin n) → c i ≡ c j →
          PT.∥ ((x : S) → f i x ≡ f j x) ∥₁) ∥₁
      labels = On.labels T₁₂ (fst D₁₁.op) reduce₁₁ D₁₁.add D₁₁.three

private
  module OddClassification where
    -- Reduction of odd operations to the third projective stage. The top
    -- restriction to the principal fibre, viewed on a sphere, suffices.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Fin.Base using (Fin)
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₖ_)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import StemThree.FiniteFamilyBound using (finite-choice)
    open import StemSeven.MiddleEven using (K)
    open TopSphere
    open import StemSeven.PowerCoefficients
    open import StemSeven.OddPlane using (module Generic; connected; Low; trivial)
    import StemSeven.CompareProjective as C

    private
      X = coHomK 4
      b = 0ₖ 4

    module Family (Y : Type₀) where
      Labels : {n : ℕ} → (Fin n → X → Y) → Type₀
      Labels {n} f = Σ[ c ∈ (Fin n → Fin 3) ] ((i j : Fin n) → c i ≡ c j →
        PT.∥ ((x : X) → f i x ≡ f j x) ∥₁)

    private
      module Classify (T : Pointed₀) (conn : isConnected 13 (typ (Ω T))) (level : isOfHLevel 14 (typ (Ω T)))
        (triv : (p : typ (Ω T)) → p ≡ sym p → p ≡ refl)
        (classes : (n : ℕ) (f : Fin n → S → typ (Ω (Ω T))) →
          PT.∥ Σ[ c ∈ (Fin n → Fin 3) ] ((i j : Fin n) → c i ≡ c j →
            PT.∥ ((x : S) → f i x ≡ f j x) ∥₁) ∥₁) where
        module G = Generic T conn level triv
        Y = typ (Ω T)
        L = typ (Ω (Ω T))
        open Family Y
        module F (low : G.Low) (n : ℕ) (f : Fin n → X → Y)
          (odd : (i : Fin n) (x : X) → f i (-ₖ x) ≡ sym (f i x)) where
          module D (i : Fin n) = G.Apply low (f i) (odd i)
          Null : Fin n → Type₀
          Null i = D.F.At i 2
          p : (i : Fin n) → f i b ≡ refl
          p i = D.p i

          module Data (h : (i : Fin n) → Null i) where
            a : Fin n → Z → L
            a i z = sym (p i) ∙ h i (b , z)
            u : Fin n → S → L
            u i s = a i (test s)
            abstract
              compare : (i j : Fin n) → ((s : S) → u i s ≡ u j s) → (x : X) → f i x ≡ f j x
              compare i j e = M.finish 3 13 enough (isConnectedSubtr 2 3 (isConnectedKn 3))
                (isOfHLevelPath' 13 level _ _) (M.compare 2 refl (p i) (p j) (h i) (h j) eq)
                where
                module M = C.On K (f i) (f j)
                eq : (z : Z) → a i z ≡ a j z
                eq = Iso.inv (elim.isIsoPrecompose test 12 (λ z → (a i z ≡ a j z)
                  , isOfHLevelPath' 12 (isOfHLevelPath' 13 level refl refl) _ _) detects) e

              solve : PT.∥ Labels f ∥₁
              solve = PT.map (λ { (c , control) → c , λ i j e →
                PT.map (compare i j) (control i j e) }) (classes n u)

          abstract
            go : PT.∥ Labels f ∥₁
            go = PT.rec PT.squash₁ Data.solve (finite-choice {l = n} {P = Null} (λ i → D.plane i))

    abstract
      labels : Low → (n : ℕ) (f : Fin n → X → typ T₁₂)
        → ((i : Fin n) (x : X) → f i (-ₖ x) ≡ sym (f i x))
        → PT.∥ Family.Labels (typ T₁₂) f ∥₁
      labels = Classify.F.go T₁₃ connected l₁₂ trivial ThreeTopClasses.labels

-- A nonzero odd map spans the odd maps up to homotopy at degree four.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (-ₖ_)
open import StemSeven.PowerCoefficients using (T₁₂; T₁₃)
open import StemSeven.OddPlane using (Low; trivial)
open OddClassification using (module Family; labels)

private
  X = coHomK 4

module On (T : Pointed₀) (f g : X → typ (Ω T)) where
  Odd : (X → typ (Ω T)) → Type₀
  Odd u = (x : X) → u (-ₖ x) ≡ sym (u x)
  Multiple = ((x : X) → f x ≡ refl) ⊎ (((x : X) → f x ≡ g x) ⊎ ((x : X) → f x ≡ sym (g x)))
  live = ¬ ((x : X) → g x ≡ refl)
  row : Fin 4 → X → typ (Ω T)
  row (0 , _) = f
  row (1 , _) = g
  row (2 , _) x = sym (g x)
  row (3 , _) x = refl
  row (suc (suc (suc (suc _))) , v) = Empty.rec v

  odd : Odd f → Odd g → (i : Fin 4) → Odd (row i)
  odd p q (0 , _) = p
  odd p q (1 , _) = q
  odd p q (2 , _) x = cong sym (q x)
  odd p q (3 , _) x = refl
  odd p q (suc (suc (suc (suc _))) , v) = Empty.rec v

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
      solve : Family.Labels (typ (Ω T)) row → PT.∥ Multiple ∥₁
      solve (c , h) = let i , j , neq , eq = pigeonhole-special {n = 3} c in
        PT.map (collide i j neq) (h i j eq)

module For (f g : X → typ T₁₂) where
  module P = On T₁₃ f g
  abstract
    multiple : Low → P.Odd f → P.Odd g → P.live → PT.∥ P.Multiple ∥₁
    multiple low p q nz = PT.rec PT.squash₁ (P.Proof.solve trivial nz)
      (labels low 4 P.row (P.odd p q))
