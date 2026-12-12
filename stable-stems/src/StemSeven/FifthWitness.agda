{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FifthWitness where

open import Cubical.Foundations.Prelude

private
  module FifthScale where
    -- Pull back a character separately along each of the five cup
    -- factors. This avoids expanding a fifth power of a scalar.
    open import Cubical.Data.Nat using (ℕ; suc; snotz; ·-comm; module PlusBis)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    import Cubical.Data.Empty as Empty
    open import Cubical.Relation.Nullary.Base using (¬_)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.RingLaws using (rightDistr-⌣)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.FifthClass using (R; module Z; by; reveal; power)
    open import StemSeven.JamesPowers using (mul)
    open import StemSeven.Residues using (reduce)
    open PlusBis

    private
      inverse : (i : Fin 5) → (i ≡ Z.1g) ⊎ (Σ[ k ∈ ℕ ] pos k ℤ[ R ]· i ≡ (1 , tt))
      inverse (0 , _) = inl (toℕ-injective {k = 5} refl)
      inverse (1 , _) = inr (1 , toℕ-injective {k = 5} refl)
      inverse (2 , _) = inr (3 , toℕ-injective {k = 5} refl)
      inverse (3 , _) = inr (2 , toℕ-injective {k = 5} refl)
      inverse (4 , _) = inr (4 , toℕ-injective {k = 5} refl)
      inverse (suc (suc (suc (suc (suc _)))) , ())

      cancel : (n : ℕ) (i : Fin 5) → ¬ n mod 5 ≡ 0 → pos n ℤ[ R ]· i ≡ Z.1g → i ≡ Z.1g
      cancel n i nz p with inverse i
      ... | inl e = e
      ... | inr (k , e) = Empty.rec (nz (cong (_mod 5) (sym (Cubical.Data.Nat.·-identityʳ n))
          ∙ sym (reduce 4 (1 , tt) n)
          ∙ cong fst (cong (pos n ℤ[ R ]·_) (sym e) ∙ sym (multiply R i n k)
            ∙ cong (λ d → pos d ℤ[ R ]· i) (·-comm n k) ∙ multiply R i k n
            ∙ cong (pos k ℤ[ R ]·_) p ∙ rUnitℤ· R (pos k))))

      module _ {X : Type₀} where
        Rel : (n : ℕ) → coHom n X → coHom n X → Type₀
        Rel n a b = (p : GroupHom (coHomGr n X) R) → isInKer p b → isInKer p a

        right : (n : ℕ) (v : coHom n X) → GroupHom (coHomGr 2 X) (coHomGr (2 +' n) X)
        fst (right n v) x = fst (by n x) v
        snd (right n v) = makeIsGroupHom λ x y → reveal n (x +ₕ y) v ∙ rightDistr-⌣ 2 n x y v
          ∙ cong₂ _+ₕ_ (sym (reveal n x v)) (sym (reveal n y v))

        abstract
          pair : (n : ℕ) (a b : coHom 2 X) (u v : coHom n X) →
            Rel 2 a b → Rel n u v → Rel (2 +' n) (fst (by n a) u) (fst (by n b) v)
          pair n a b u v rel prev p z = prev (compGroupHom (by n a) p)
            (rel (compGroupHom (right n v) p) z)

          raise : (a b : coHom 2 X) → Rel 2 a b → Rel 10 (power a) (power b)
          raise a b rel = pair 8 a b _ _ rel (pair 6 a b _ _ rel
            (pair 4 a b _ _ rel (pair 2 a b a b rel rel)))

    abstract
      scale : {X : Type₀} (p : GroupHom (coHomGr 10 X) R) (n : ℕ) (a : coHom 2 X) →
        ¬ n mod 5 ≡ 0 → isInKer p (power (mul n a)) → isInKer p (power a)
      scale p n a nz = raise a (mul n a) (λ q e →
        cancel n (fst q a) nz (sym (homPresℤ· q a (pos n)) ∙ e)) p

      sign : {X : Type₀} (p : GroupHom (coHomGr 10 X) R) (a : coHom 2 X) →
        isInKer p (power (-ₕ a)) → isInKer p (power a)
      sign p a = raise a (-ₕ a) (λ q e → sym (GroupTheory.invInv R (fst q a))
        ∙ cong Z.inv (sym (IsGroupHom.presinv (snd q) a) ∙ e) ∙ GroupTheory.inv1g R) p

private
  module ProjectiveDetect where
    -- The top power of the Euler class on CP⁵ is a unit modulo five.
    -- A class coming from ΩS³ must vanish under the same measurement.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv
    open import Cubical.Data.Nat using (ℕ; snotz; module PlusBis)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Int using (pos)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import StemThree.CyclicCoordinateBound using (modulo)
    open import StemSeven.JamesPowers using (mul)
    open import StemSeven.FifthRead using (read; power-read)
    open import StemSeven.FifthClass using (power; by; reveal; R; vanishes)
    open FifthScale using (scale; sign)
    open import StemSeven.ProjectiveExtension using (module CP; L; basis; obs; extend'; Extension)
    open import StemSeven.ProjectiveCoordinate using (t; incl5; injective; pull10)
    import StemSeven.ProjectiveCoordinate as Coord
    import StemSeven.CircleUnit as Unit
    import StemSeven.CircleFifth as Circle
    import StemSeven.ProjectiveExtension as P
    open PlusBis

    private
      module Natural {A B : Type₀} (f : A → B) where
        cup : (n : ℕ) (a : coHom 2 B) (b : coHom n B) →
          fst (by n (coHomFun 2 f a)) (coHomFun n f b) ≡ coHomFun (2 +' n) f (fst (by n a) b)
        cup n a b = reveal n _ _ ∙ actual a b ∙ cong (coHomFun _ f) (sym (reveal n a b))
          where
          actual : (x : coHom 2 B) (y : coHom n B) →
            coHomFun 2 f x ⌣ coHomFun n f y ≡ coHomFun (2 +' n) f (x ⌣ y)
          actual = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl

        abstract
          natural : (a : coHom 2 B) → power (coHomFun 2 f a) ≡ coHomFun 10 f (power a)
          natural a = cong (fst (by 8 b))
            (cong (fst (by 6 b)) (cong (fst (by 4 b)) (cup 2 a a) ∙ cup 4 a x)
              ∙ cup 6 a y) ∙ cup 8 a z
            where
            b : coHom 2 A
            b = coHomFun 2 f a
            x : coHom 4 B
            x = fst (by 2 a) a
            y : coHom 6 B
            y = fst (by 4 a) x
            z : coHom 8 B
            z = fst (by 6 a) y

      X = CP.HP 5
      B = CP.HP 1
      V = coHomGr 2 B
      restrict = coHomMorph 2 incl5
      ev : GroupHom (coHomGr 10 X) R
      ev = compGroupHom (GroupEquiv→GroupHom (compGroupEquiv (invGroupEquiv pull10) Unit.top)) (modulo 4)

      abstract
        survives : ¬ isInKer ev (power t)
        survives h = snotz (cong fst (sym unit ∙ h))
          where
          unit : fst ev (power t) ≡ fst (modulo 4) (pos 1)
          unit = cong (fst ev) (Natural.natural (CP.classifier 5) Circle.c)
            ∙ cong (λ v → fst (modulo 4) (fst (fst Unit.top) v))
              (retEq (fst pull10) (power Circle.c)) ∙ cong (fst (modulo 4)) Unit.top-unit

        go : (a : coHom 2 X) → fst restrict a ≡ read basis → ¬ isInKer ev (power a) →
          (n m l : ℕ) → ¬ n mod 5 ≡ 0 → ¬ m mod 5 ≡ 0 → ¬ l mod 5 ≡ 0 → (g : X → L) →
            fst restrict (read g) ≡ mul n (mul m (mul l (read basis))) → ⊥
        go a unit init n m l nz mz lz g r = init (scale ev l a lz
          (scale ev m (mul l a) mz (scale ev n (mul m (mul l a)) nz
            (cong (λ u → fst ev (power u)) (sym match) ∙ vanishes ev g))))
          where
          multi : (k : ℕ) (b : coHom 2 X) → fst restrict (mul k b) ≡ mul k (fst restrict b)
          multi k b = homPresℤ· restrict b (pos k)
          path : fst restrict (mul n (mul m (mul l a))) ≡ mul n (mul m (mul l (read basis)))
          path = multi n _ ∙ cong (mul n) (multi m _ ∙ cong (mul m) (multi l a ∙ cong (mul l) unit))
          match : read g ≡ mul n (mul m (mul l a))
          match = injective _ _ (r ∙ sym path)

      either : (fst restrict t ≡ read basis) ⊎ (fst restrict t ≡ GroupStr.inv (snd V) (read basis)) →
        (n m l : ℕ) → ¬ n mod 5 ≡ 0 → ¬ m mod 5 ≡ 0 → ¬ l mod 5 ≡ 0 → (g : X → L) →
        fst restrict (read g) ≡ mul n (mul m (mul l (read basis))) → ⊥
      either (inl p) = go t p survives
      either (inr p) = go (-ₕ t) (IsGroupHom.presinv (snd restrict) t
        ∙ cong (GroupStr.inv (snd V)) p ∙ GroupTheory.invInv V _) (λ z → survives (sign ev t z))

    abstract
      no-extension : (n m l : ℕ) → ¬ n mod 5 ≡ 0 → ¬ m mod 5 ≡ 0 → ¬ l mod 5 ≡ 0 →
        (g : X → L) → ((x : B) → g (incl5 x) ≡ P.power n (P.power m (P.power l (basis x)))) → ⊥
      no-extension n m l nz mz lz g e = either Coord.sign n m l nz mz lz g
        (cong read (funExt e) ∙ power-read n (λ x → P.power m (P.power l (basis x)))
          ∙ cong (mul n) (power-read m (λ x → P.power l (basis x)) ∙ cong (mul m) (power-read l basis)))

private
  module ProjectiveLineClass where
    -- A single integer suffices to compare restrictions to CP¹.  This
    -- retains the unpointed restriction used in the projective induction.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (rCancel; rUnit)
    open import Cubical.Data.Int using (ℤ)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
    open import HopfStable.PositiveHopf using (degree-basis)
    open import StemSeven.ProjectiveExtension using (module CP; L; line; module Sphere)
    open import StemSeven.ProjectiveFour using (bottom)

    Map = CP.HP 4 → L
    private
      h : Map → S₊ 2 → L
      h f x = f (bottom (invEq line x))
      c : Map → L
      c f = h f (ptSn 2)
      anchor : (f : Map) → T.∥ c f ≡ refl ∥₁
      anchor f = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
        (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3))) (c f) refl))
      b : Map → S₊∙ 2 →∙ Ω (S₊∙ 3)
      b f = (λ x → h f x ∙ sym (c f)) , rCancel (c f)
      i = botᵣIso {A = S₊∙ 2} 2
      chart = fst (degree-basis 2)

    degree : Map → ℤ
    degree f = invEq chart (Sphere.value 1 (h f))

    private
      read : (f : Map) → c f ≡ refl → (x : CP.HP 1) →
        fst (b f) (fst line x) ≡ f (bottom x)
      read f p x = cong (λ v → h f (fst line x) ∙ sym v) p ∙ sym (rUnit _)
        ∙ cong (λ a → f (bottom a)) (retEq line x)

    abstract
      restrict : (f g : Map) → degree f ≡ degree g →
        T.∥ ((x : CP.HP 1) → f (bottom x) ≡ g (bottom x)) ∥₁
      restrict f g e = T.rec T.squash₁ (λ p → T.map2 (λ cf cg x →
        sym (read f cf x) ∙ cong (λ k → fst k (fst line x))
          (sym (Iso.ret i (b f)) ∙ cong (Iso.inv i) p ∙ Iso.ret i (b g)) ∙ read g cg x)
          (anchor f) (anchor g)) (Iso.fun ST.PathIdTrunc₀Iso eq)
        where
        eq : ST.∣ Iso.fun i (b f) ∣₂ ≡ ST.∣ Iso.fun i (b g) ∣₂
        eq = sym (secEq chart (Sphere.value 1 (h f))) ∙ cong (fst chart) e
          ∙ secEq chart (Sphere.value 1 (h g))

private
  module ProjectiveCanonical where
    -- The normalized class is independent of the entire extension
    -- through CP⁴. Its value on the projective line already specifies it.
    open import Cubical.Data.Int using (ℤ; pos)
    open import Cubical.Data.Nat using (ℕ; _·_)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.JamesThirdStem using (EtaOnto)
    open import StemSeven.ProjectiveExtension using (module CP; obs)
    open ProjectiveLineClass public using (degree; Map)
    open ProjectiveLineClass using (restrict)
    open import StemSeven.ProjectiveLast public using (G)
    open import StemSeven.ProjectiveFour using (bottom; Result)
    open import StemSeven.ProjectiveFifth using (agree)

    module H = GroupStr (snd G)
    read : Map → fst G
    read f = pos 48 ℤ[ G ]· obs 4 f

    abstract
      on-line : EtaOnto → (f g : Map) → ((x : CP.HP 1) → f (bottom x) ≡ g (bottom x)) →
        read f ≡ read g
      on-line eta f g on = multiply G (obs 4 f) 6 8
        ∙ cong (pos 6 ℤ[ G ]·_) (agree eta f g on) ∙ sym (multiply G (obs 4 g) 6 8)

      by-degree : EtaOnto → (f g : Map) → degree f ≡ degree g → read f ≡ read g
      by-degree eta f g eq = T.rec (H.is-set _ _) (on-line eta f g) (restrict f g eq)

    module On (eta : EtaOnto) (build : T.∥ Result ∥₁) where
      private
        value : Result → fst G
        value (f , _) = read f
        equal : (x y : Result) → value x ≡ value y
        equal (f , p) (g , q) = on-line eta f g λ z → p z ∙ sym (q z)
        select = T.rec→Set H.is-set value equal

      element : fst G
      element = select build

      abstract
        agrees : (v : Result) → element ≡ read (fst v)
        agrees v = cong select (T.squash₁ build T.∣ v ∣₁)

-- The top obstruction for CP⁵ cannot be killed by any integer
-- prime to five. Its 48-fold multiple is independent of choices.
open import Cubical.Data.Nat using (ℕ; snotz; discreteℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.ProjectiveExtension using (module CP; L; basis; obs; extend'; power; Extension)
open ProjectiveDetect using (no-extension)
open import StemSeven.ProjectiveFour using (Result; bottom; construct)
open import StemSeven.ProjectiveBasis using (twice)
open import StemSeven.ProjectiveDegree using (degree; degree-four)
open ProjectiveCanonical using (G; read)

import StemSeven.ProjectiveFifth as Fifth
open import StemSeven.JamesThirdStem using (EtaOnto)

private
  module H = GroupStr (snd G)

abstract
  obstruction : (m l n : ℕ) → ¬ m mod 5 ≡ 0 → ¬ l mod 5 ≡ 0 →
    (f : CP.HP 4 → L) → ((x : CP.HP 1) → f (bottom x) ≡ power m (power l (basis x))) →
    pos n ℤ[ G ]· obs 4 f ≡ H.1g → n mod 5 ≡ 0
  obstruction m l n mz lz f eq p = check (discreteℕ (n mod 5) 0)
    where
    check : Cubical.Relation.Nullary.Dec (n mod 5 ≡ 0) → n mod 5 ≡ 0
    check (yes e) = e
    check (no nz) = Empty.rec (T.rec isProp⊥ impossible (extend' 4 n f p))
      where
      impossible : Extension 4 n f → ⊥
      impossible (g , r) = no-extension n m l nz mz lz g
        (λ x → r (bottom x) ∙ cong (power n) (eq x))

  divides : (v : Result) (n : ℕ) → pos n ℤ[ G ]· obs 4 (fst v) ≡ H.1g → n mod 5 ≡ 0
  divides v n = obstruction 56 24 n snotz snotz (fst v) (snd v)

  detects : (v : Result) → ¬ read (fst v) ≡ H.1g
  detects v p = snotz (divides v 48 p)

module On (eta : EtaOnto) where
  abstract
    build : T.∥ Result ∥₁
    build = construct eta twice degree

    kills : (v : Result) → pos 240 ℤ[ G ]· obs 4 (fst v) ≡ H.1g
    kills = Fifth.period eta twice degree-four

  open ProjectiveCanonical.On eta build public
  abstract
    period : pos 5 ℤ[ G ]· element ≡ H.1g
    period = T.rec (H.is-set _ _) (λ v → cong (pos 5 ℤ[ G ]·_) (agrees v)
      ∙ Fifth.five eta twice degree-four v) build

    nonzero : ¬ element ≡ H.1g
    nonzero p = T.rec isProp⊥ (λ v → detects v (sym (agrees v) ∙ p)) build
