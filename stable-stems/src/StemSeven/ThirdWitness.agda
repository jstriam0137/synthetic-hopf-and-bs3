{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdWitness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)

private
  module ThirdCoordinate where
    -- The Euler cube gives a unit in H⁶(CP³). Use the same Euler
    -- class and orientation comparison as in the degree-five test.
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isoFunInjective)
    open import Cubical.Foundations.HLevels using (isOfHLevel)
    open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ; module PlusBis)
    open import Cubical.Data.Sum.Base using (_⊎_)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
    open import Cubical.HITs.Sn using (sphereConnected)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as T
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣)
    open import TorusSmallRestriction using (BT)
    open import StemSeven.ProjectiveExtension using (module CP; total; basis)
    open import StemSeven.ProjectiveThree using (bottom)
    open import StemSeven.FifthRead using (read)
    import StemSeven.CircleFifth as U
    import StemSeven.ProjectiveCoordinate as F
    open PlusBis

    X = CP.HP 3
    B = CP.HP 1
    c : coHom 2 X
    c = coHomFun 2 (CP.classifier 3) U.c
    restrict = coHomMorph 2 bottom

    cube : {Y : Type₀} → coHom 2 Y → coHom 6 Y
    cube x = x ⌣ (x ⌣ x)

    private
      conn : (n k : ℕ) → isConnected k (CP.Total n) → isConnectedFun k (CP.classifier n)
      conn n k h b = T.rec isPropIsContr (λ p → subst (λ u → isConnected k (fiber (CP.classifier n) u)) p
        (isConnectedRetractFromIso k e h))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt BT) b))
        where
        e : Iso (fiber (CP.classifier n) (pt BT)) (CP.Total n)
        Iso.fun e (v , r) = v , sym r
        Iso.inv e (v , r) = v , sym r
        Iso.sec e _ = refl
        Iso.ret e _ = refl

      abstract
        low : isConnectedFun 4 (CP.classifier 1)
        low = conn 1 4 (isConnectedRetractFromIso 4 (equivToIso (total 1)) (sphereConnected 3))

        high : isConnectedFun 8 (CP.classifier 3)
        high = conn 3 8 (isConnectedRetractFromIso 8 (equivToIso (total 3)) (sphereConnected 7))

      pull : (n k : ℕ) → isOfHLevel (2 + k) (coHomK k) → isConnectedFun (2 + k) (CP.classifier n) →
        GroupEquiv (coHomGr k (typ BT)) (coHomGr k (CP.HP n))
      fst (pull n k level h) = isoToEquiv (ST.setTruncIso (elim.isIsoPrecompose (CP.classifier n)
        (2 + k) (λ _ → coHomK k , level) h))
      snd (pull n k level h) = snd (coHomMorph k (CP.classifier n))

      p₁ = pull 1 2 (T.isOfHLevelTrunc 4) low
      p₃ = pull 3 2 (T.isOfHLevelTrunc 4) (isConnectedFunSubtr 4 4 _ high)
      p₆ = pull 3 6 (T.isOfHLevelTrunc 8) high

      abstract
        natural : (x : coHom 2 (typ BT)) → cube (coHomFun 2 (CP.classifier 3) x) ≡ fst (fst p₆) (cube x)
        natural = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

        commute : (x : coHom 2 (typ BT)) →
          fst restrict (coHomFun 2 (CP.classifier 3) x) ≡ coHomFun 2 (CP.classifier 1) x
        commute = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

        line : (x : coHom 2 (typ BT)) → coHomFun 2 F.incl5 (coHomFun 2 (CP.classifier 5) x)
          ≡ fst restrict (coHomFun 2 (CP.classifier 3) x)
        line = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

      up : GroupEquiv (coHomGr 2 (typ BT)) (coHomGr 6 (typ BT))
      up = compGroupEquiv (U.up 1) (U.up 3)

      abstract
        at-cube : cube U.c ≡ fst (fst up) U.c
        at-cube = assoc-⌣ 2 2 2 U.c U.c U.c
          ∙ cong (λ p → subst (λ n → coHom n (typ BT)) p ((U.c ⌣ U.c) ⌣ U.c))
            (isSetℕ _ _ (sym (+'-assoc 2 2 2)) refl) ∙ transportRefl _
          ∙ cong (_⌣ U.c) (sym (U.step 1 U.c)) ∙ sym (U.step 3 _)

      total-map = compGroupEquiv up p₆

    coordinate : GroupHom (coHomGr 6 X) ℤGroup
    coordinate = GroupEquiv→GroupHom (compGroupEquiv (invGroupEquiv total-map) U.coordinate)

    abstract
      unit : fst coordinate (cube c) ≡ pos 1
      unit = cong (fst (fst U.coordinate)) (cong (invEq (fst total-map))
        (natural U.c ∙ cong (fst (fst p₆)) at-cube) ∙ retEq (fst total-map) U.c) ∙ U.unit

      sign : (fst restrict c ≡ read basis) ⊎ (fst restrict c ≡ -ₕ read basis)
      sign = subst (λ x → (x ≡ read basis) ⊎ (x ≡ -ₕ read basis)) (line U.c) F.sign

      injective : (x y : coHom 2 X) → fst restrict x ≡ fst restrict y → x ≡ y
      injective x y same = sym (secEq (fst p₃) x) ∙ cong (fst (fst p₃))
        (isoFunInjective (equivToIso (fst p₁)) _ _ (sym (path x) ∙ same ∙ path y)) ∙ secEq (fst p₃) y
        where
        path : (z : coHom 2 X) → fst restrict z ≡ fst (fst p₁) (invEq (fst p₃) z)
        path z = cong (fst restrict) (sym (secEq (fst p₃) z)) ∙ commute (invEq (fst p₃) z)

private
  module ThirdDetect where
    -- No map CP³ → ΩS³ has bottom degree eight. Its Euler cube
    -- would be a unit modulo three, whereas the first two divided-power
    -- identities force it to vanish modulo three.
    open import Cubical.Data.Nat using (ℕ; suc; snotz; module PlusBis)
    open import Cubical.Data.Fin.Base using (toℕ-injective)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Data.Empty using (⊥)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣; rightDistr-⌣)
    open import JamesThreeLetterProduct using (linear; quadratic; cubic)
    open import StemThree.CyclicCoordinateBound using (modulo)
    open import StemSeven.ProjectiveExtension using (L; power; basis)
    open import StemSeven.ProjectiveThree using (bottom)
    open import StemSeven.FifthRead using (read; power-read; linear-read; word-map)
    open import StemSeven.JamesPowers using (mul; W; square; third)
    open ThirdCoordinate
    import StemSeven.TorsionTransfer as TT
    open PlusBis

    private
      Z = ℤGroup/ 3
      module H = GroupStr (snd Z)
      ev = compGroupHom coordinate (modulo 2)

      three : (x : fst Z) → pos 3 ℤ[ Z ]· x ≡ H.1g
      three (0 , _) = toℕ-injective {k = 3} refl
      three (1 , _) = toℕ-injective {k = 3} refl
      three (2 , _) = toℕ-injective {k = 3} refl
      three (suc (suc (suc _)) , ())

      Rel : (n : ℕ) → coHom n X → coHom n X → Type₀
      Rel n a b = (χ : GroupHom (coHomGr n X) Z) → isInKer χ b → isInKer χ a

      left : (n : ℕ) → coHom 2 X → GroupHom (coHomGr n X) (coHomGr (2 +' n) X)
      left n a = (a ⌣_) , makeIsGroupHom (leftDistr-⌣ 2 n a)
      right : (n : ℕ) → coHom n X → GroupHom (coHomGr 2 X) (coHomGr (2 +' n) X)
      right n b = (_⌣ b) , makeIsGroupHom (λ x y → rightDistr-⌣ 2 n x y b)

      abstract
        pair : (n : ℕ) (a b : coHom 2 X) (u v : coHom n X) →
          Rel 2 a b → Rel n u v → Rel (2 +' n) (a ⌣ u) (b ⌣ v)
        pair n a b u v first second χ p = second (compGroupHom (left n a) χ)
          (first (compGroupHom (right n v) χ) p)

        eight : (a : coHom 2 X) → Rel 2 a (mul 8 a)
        eight a χ p = sym (snd (TT.eight 1) Z (fst χ a) (three _))
          ∙ cong (pos (fst (TT.eight 1)) ℤ[ Z ]·_) (sym (homPresℤ· χ a (pos 8)) ∙ p)
          ∙ rUnitℤ· Z (pos (fst (TT.eight 1)))

        opposite : (a : coHom 2 X) → Rel 2 a (-ₕ a)
        opposite a χ p = sym (GroupTheory.invInv Z (fst χ a))
          ∙ cong H.inv (sym (IsGroupHom.presinv (snd χ) a) ∙ p) ∙ GroupTheory.inv1g Z

        triple : (a b : coHom 2 X) → Rel 2 a b → Rel 6 (cube a) (cube b)
        triple a b eq = pair 4 a b _ _ eq (pair 2 a b a b eq eq)

        divided : (a : coHom 2 X) (u : coHom 4 X) (v : coHom 6 X) →
          a ⌣ a ≡ mul 2 u → a ⌣ u ≡ mul 3 v → isInKer ev (cube a)
        divided a u v sq th = cong (fst q) sq ∙ homPresℤ· q u (pos 2)
          ∙ cong (pos 2 ℤ[ Z ]·_) (cong (fst ev) th ∙ homPresℤ· ev v (pos 3) ∙ three _)
          ∙ rUnitℤ· Z (pos 2)
          where
          q : GroupHom (coHomGr 4 X) Z
          q = compGroupHom (left 4 a) ev

        vanishes : (f : X → L) → isInKer ev (cube (read f))
        vanishes f = cong (λ a → fst ev (cube a)) (linear-read f)
          ∙ divided ST.∣ (λ x → linear (word-map (f x))) ∣₂
            ST.∣ (λ x → quadratic (word-map (f x))) ∣₂
            ST.∣ (λ x → cubic (word-map (f x))) ∣₂
            (square (λ x → word-map (f x))) (third (λ x → word-map (f x)))

        contradiction : isInKer ev (cube c) → ⊥
        contradiction p = snotz (cong fst (sym (cong (fst (modulo 2)) unit) ∙ p))

        detect : (g : X → L) → fst restrict (read g) ≡ mul 8 (read basis) →
          (a : coHom 2 X) → fst restrict a ≡ read basis → Rel 2 c a → ⊥
        detect g r a b eq = contradiction (triple c a eq ev
          (triple a (mul 8 a) (eight a) ev
            (cong (λ x → fst ev (cube x)) (sym match) ∙ vanishes g)))
          where
          match : read g ≡ mul 8 a
          match = injective _ _ (r ∙ sym (homPresℤ· restrict a (pos 8) ∙ cong (mul 8) b))

      either : (g : X → L) → fst restrict (read g) ≡ mul 8 (read basis) →
        (fst restrict c ≡ read basis) ⊎ (fst restrict c ≡ -ₕ read basis) → ⊥
      either g e (inl p) = detect g e c p (λ _ h → h)
      either g e (inr p) = detect g e (-ₕ c) (IsGroupHom.presinv (snd restrict) c
        ∙ cong (-ₕ_) p ∙ GroupTheory.invInv (coHomGr 2 B) _) (opposite c)

    abstract
      no-extension : (g : X → L) → ((x : B) → g (bottom x) ≡ power 8 (basis x)) → ⊥
      no-extension g p = either g (cong read (funExt p) ∙ power-read 8 basis) sign

-- Start with twice the suspension unit on CP¹. Extensions to CP²
-- exist. Since π₅(S³) has exponent two, the fourfold obstruction to
-- extending farther is independent of the chosen extension. This
-- produces a specified class in π₆(S³).
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; rCancel; rUnit)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.ProjectiveExtension using (module CP; L; obs; power; Extension; extend; extend'; basis)
open import StemSeven.ProjectiveThree using (four; six; power-times)
open import StemSeven.ProjectiveAddition using (add; scale; zero)
open import StemSeven.ProjectiveCollapse using (step)
open import StemSeven.CircleExponents using (five)
open ThirdDetect using (no-extension)

G = π'Gr 5 (S₊∙ 3)
Result = Extension 1 2 basis
value : Result → fst G
value (f , _) = pos 4 ℤ[ G ]· obs 2 f

private
  module H = GroupStr (snd G)

  abstract
    agree : (f g : CP.HP 2 → L) → ((x : CP.HP 1) → f (CP.inclusion 1 x) ≡ g (CP.inclusion 1 x)) →
      pos 2 ℤ[ G ]· obs 2 f ≡ pos 2 ℤ[ G ]· obs 2 g
    agree f g on-line =
      cong (pos 2 ℤ[ G ]·_) (cong (obs 2) (funExt split) ∙ add 2 d g)
      ∙ ℤ·isHom (pos 2) (Group→AbGroup G (π'-comm 4)) (obs 2 d) (obs 2 g)
      ∙ cong (H._· (pos 2 ℤ[ G ]· obs 2 g)) killed ∙ H.·IdL _
      where
      d : CP.HP 2 → L
      d x = f x ∙ sym (g x)
      split : (x : CP.HP 2) → f x ≡ d x ∙ g x
      split x = rUnit (f x) ∙ cong (f x ∙_) (sym (lCancel (g x))) ∙ assoc (f x) (sym (g x)) (g x)
      null : (x : CP.HP 1) → d (CP.inclusion 1 x) ≡ refl
      null x = cong (_∙ sym (g (CP.inclusion 1 x))) (on-line x) ∙ rCancel (g (CP.inclusion 1 x))
      killed : pos 2 ℤ[ G ]· obs 2 d ≡ H.1g
      killed = sym (scale 2 2 d) ∙ T.rec (H.is-set _ _)
        (λ path → cong (obs 2) (funExt path) ∙ zero 2) (step 1 2 five d null)

    unique : (x y : Result) → value x ≡ value y
    unique (f , p) (g , q) = multiply G (obs 2 f) 2 2
      ∙ cong (pos 2 ℤ[ G ]·_) (agree f g (λ z → p z ∙ sym (q z))) ∙ sym (multiply G (obs 2 g) 2 2)

    detected : (x : Result) → ¬ value x ≡ 1π' 6
    detected (f , p) e = T.rec isProp⊥ (λ { (g , h) → no-extension g
      (λ z → h (CP.inclusion 1 z) ∙ cong (power 4) (p z) ∙ power-times 4 2 (basis z)) })
      (extend' 2 4 f e)

  choose = T.rec→Set H.is-set value unique

abstract
  build : T.∥ Result ∥₁
  build = extend 1 2 four basis

element : fst G
element = choose build

abstract
  agrees : (x : Result) → element ≡ value x
  agrees x = cong choose (T.squash₁ build T.∣ x ∣₁)

  period : pos 3 ℤ[ G ]· element ≡ 1π' 6
  period = T.rec (H.is-set _ _) (λ v → cong (pos 3 ℤ[ G ]·_) (agrees v)
    ∙ sym (multiply G (obs 2 (fst v)) 3 4) ∙ six (obs 2 (fst v))) build

  nonzero : ¬ element ≡ 1π' 6
  nonzero p = T.rec isProp⊥ (λ v → detected v (sym (agrees v) ∙ p)) build
