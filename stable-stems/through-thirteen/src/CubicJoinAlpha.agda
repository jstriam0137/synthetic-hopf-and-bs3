{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicJoinAlpha where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq; secEq; invEquiv; idEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rCancel; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere'≡)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun; invSusp; toSusp; toSusp-invSusp; suspFunComp; congSuspEquiv)
import Cubical.HITs.Join as J
import StemSeven.JamesJoin as JJ

module JoinDouble where
  -- Doubling after two suspensions is natural for unpointed maps.
  -- If reflection on the source fixes a map, we obtain an actual
  -- nullhomotopy of its double, not merely equality of classes.
  open import SyntheticGeometry.BS3.SuspensionInversion using (module Stable)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; sphere→Join; join→Sphere)
  import StableStems.JoinSwap as Swap
  open import SyntheticGeometry.BS3.Polar.JoinMaps using (map-compose)

  SS : Type₀ → Pointed₀
  SS A = Susp∙ (Susp A)
  up : {A B : Type₀} → (A → B) → SS A →∙ SS B
  up f = suspFun (suspFun f) , refl

  D : (A : Type₀) → SS A →∙ SS A
  fst (D A) north = north
  fst (D A) south = north
  fst (D A) (merid x i) = (toSusp (Susp∙ A) x ∙ toSusp (Susp∙ A) x) i
  snd (D A) = refl

  private
    variable A B C : Type₀

  private
    up₁ : (A → B) → Susp∙ A →∙ Susp∙ B
    up₁ f = suspFun f , refl

  module _ where
    compose : (g : B → C) (f : A → B) → up g ∘∙ up f ≡ up (g ∘ f)
    compose g f = ΣPathP
      (sym (suspFunComp (suspFun g) (suspFun f)) , λ i → rUnit refl (~ i))
        ∙ cong up₁ (sym (suspFunComp g f))

    natural : (f : A → B) → up f ∘∙ D A ≡ D B ∘∙ up f
    natural {A} {B} f = ΣPathP (funExt eq , refl)
      where
      p : Susp A → north {A = Susp A} ≡ north
      p = toSusp (Susp∙ A)
      L : Susp (Susp A) → Susp (Susp B)
      L = fst (up f)
      one : (x : Susp A) → cong L (p x) ≡ toSusp (Susp∙ B) (suspFun f x)
      one x = cong-∙ L (merid x) (sym (merid north))
      eq : (x : Susp (Susp A)) → L (fst (D A) x) ≡ fst (D B) (L x)
      eq north = refl
      eq south = refl
      eq (merid x i) j = (cong-∙ L (p x) (p x) ∙ cong₂ _∙_ (one x) (one x)) j i

    cancel : (f : Susp A → B) → f ∘ invSusp ≡ f →
      up f ∘∙ D (Susp A) ≡ const∙ _ _
    cancel {A} {B} f fix = constantPointed≡ _ (funExt eq)
      where
      p : Susp (Susp A) → north {A = Susp (Susp A)} ≡ north
      p = toSusp (Susp∙ (Susp A))
      L : Susp (Susp (Susp A)) → Susp (Susp B)
      L = fst (up f)
      reflect : suspFun f ∘ invSusp ≡ suspFun f
      reflect = cong (suspFun f ∘_) (sym (funExt (Stable.stable-flip A)))
        ∙ sym (suspFunComp f invSusp) ∙ cong suspFun fix
      one : (x : Susp (Susp A)) → cong L (p x) ≡ sym (cong L (p x))
      one x = let t = toSusp (Susp∙ B) in
        cong-∙ L (merid x) (sym (merid north))
        ∙ cong t (sym (funExt⁻ reflect x))
        ∙ sym (cong-∙ L (merid (invSusp x)) (sym (merid north)))
        ∙ cong (cong L) (toSusp-invSusp (Susp A , north) x)
      eq : (x : Susp (Susp (Susp A))) → L (fst (D (Susp A)) x) ≡ north
      eq north = refl
      eq south = refl
      eq (merid x i) j = (cong-∙ L (p x) (p x)
        ∙ cong (cong L (p x) ∙_) (one x) ∙ rCancel (cong L (p x))) j i

module JoinPair where
  -- Naturality in the two free variables lets adjacent squares share
  -- an actual middle map. The two nullhomotopies below have no truncation.
  open JoinDouble using (D; up; compose; natural; cancel)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; sphere→Join; join→Sphere)
  open import SyntheticGeometry.BS3.SuspensionInversion using (module Stable)
  open import SyntheticGeometry.BS3.Polar.JoinMaps using (map-id; map-compose; map-homotopy)
  import SyntheticGeometry.BS3.Selected.JoinAssociatorNaturality as Assoc
  import StableStems.JoinSwap as Swap
  open import Cubical.HITs.Susp using (invSusp)

  private
    variable X Y A B C E : Type₀

  Doubled : (A → B) → Type₀
  Doubled {A} f = up f ∘∙ D A ≡ const∙ _ _

  flip : (k : ℕ) → JJ.Suspⁿ k (Susp A) → JJ.Suspⁿ k (Susp A)
  flip zero = invSusp
  flip (suc k) = invSusp

  flip-step : (k : ℕ) → flip {A} (suc k) ≡ suspFun (flip k)
  flip-step zero = sym (funExt (Stable.stable-flip _))
  flip-step (suc k) = sym (funExt (Stable.stable-flip _))

  abstract
    through : (f : A → B) (g : B → C) (h : C → E) →
      Doubled g → Doubled (h ∘ g ∘ f)
    through {A} {B} f g h p =
      cong (_∘∙ D A) (sym (compose h (g ∘ f)) ∙ cong (up h ∘∙_) (sym (compose g f)))
      ∙ ∘∙-assoc (up h) _ _
      ∙ cong (up h ∘∙_) (∘∙-assoc (up g) (up f) (D A)
        ∙ cong (up g ∘∙_) (natural f)
        ∙ sym (∘∙-assoc (up g) (D B) (up f)) ∙ cong (_∘∙ up f) p)
      ∙ constantPointed≡ _ refl

    raised : (k : ℕ) (g : Susp A → B) → g ∘ invSusp ≡ g →
      JJ.up k g ∘ flip k ≡ JJ.up k g
    raised zero g p = p
    raised (suc k) g p = cong (suspFun (JJ.up k g) ∘_) (flip-step k)
      ∙ sym (suspFunComp (JJ.up k g) (flip k)) ∙ cong suspFun (raised k g p)

  module At (f : S₊ 8 → S₊ 5) where
    private
      M = S₊ 8
      N = S₊ 5
      iM = idfun M
      iN = idfun N
      square = J.join→ f f
      m = isoToEquiv (IsoSphereJoin 8 8)
      n = isoToEquiv (IsoSphereJoin 5 5)
      z : S₊ 17 → S₊ 11
      z = fst n ∘ square ∘ invEq m
      module Even = Swap.Orientation.Even 6 32 refl
      module Odd = Swap.Orientation.Odd 3 12 refl

      swap : (x : J.join M M) → square (J.join-commFun x) ≡ J.join-commFun (square x)
      swap (J.inl x) = refl
      swap (J.inr y) = refl
      swap (J.push x y i) = refl

      abstract
        fixed : z ∘ invSusp ≡ z
        fixed = funExt λ x → cong z (sym (invSphere'≡ x))
          ∙ cong (fst n ∘ square) (Even.inverse-swap x)
          ∙ cong (fst n) (swap (invEq m x)) ∙ Odd.swap (square (invEq m x))

        split : (k : ℕ) → JJ.up k square ≡ JJ.up k (invEq n) ∘ JJ.up k z ∘ JJ.up k (fst m)
        split zero = funExt λ w → sym (retEq n (square w)) ∙ cong (invEq n ∘ fst n ∘ square) (sym (retEq m w))
        split (suc k) = cong suspFun (split k) ∙ suspFunComp _ _
          ∙ cong (suspFun (JJ.up k (invEq n)) ∘_) (suspFunComp _ _)

        first : J.join→ square iN ≡ invEq (JJ.chart 5 (J.join N N)) ∘
          JJ.up 6 (invEq n) ∘ JJ.up 6 z ∘ JJ.up 6 (fst m) ∘ fst (JJ.chart 5 (J.join M M))
        first = funExt λ u → sym (retEq (JJ.chart 5 (J.join N N)) _)
          ∙ cong (invEq (JJ.chart 5 (J.join N N))) (JJ.natural 5 square u ∙ funExt⁻ (split 6) _)

        second : J.join→ iM square ≡ invEq (JJ.left 8 (J.join N N)) ∘
          JJ.up 9 (invEq n) ∘ JJ.up 9 z ∘ JJ.up 9 (fst m) ∘ fst (JJ.left 8 (J.join M M))
        second = funExt λ u → sym (retEq (JJ.left 8 (J.join N N)) _)
          ∙ cong (invEq (JJ.left 8 (J.join N N))) (JJ.natural-left 8 square u ∙ funExt⁻ (split 9) _)

        left-double : Doubled (J.join→ square iN)
        left-double = subst Doubled (sym first)
          (through (JJ.up 6 (fst m) ∘ fst (JJ.chart 5 (J.join M M))) (JJ.up 6 z)
            (invEq (JJ.chart 5 (J.join N N)) ∘ JJ.up 6 (invEq n))
            (cancel (JJ.up 6 z) (raised 6 z fixed)))

        right-double : Doubled (J.join→ iM square)
        right-double = subst Doubled (sym second)
          (through (JJ.up 9 (fst m) ∘ fst (JJ.left 8 (J.join M M))) (JJ.up 9 z)
            (invEq (JJ.left 8 (J.join N N)) ∘ JJ.up 9 (invEq n))
            (cancel (JJ.up 9 z) (raised 9 z fixed)))

    l = J.join→ f (idfun (J.join N N))
    mid = J.join→ iM (J.join→ f iN)
    r = J.join→ iM (J.join→ iM f)

    abstract
      left : Doubled (l ∘ mid)
      left = subst Doubled (sym (funExt eq))
        (through (invEq J.joinAssocDirect) (J.join→ square iN) (fst J.joinAssocDirect) left-double)
        where
        eq : (x : J.join M (J.join M N)) → l (mid x) ≡
          fst J.joinAssocDirect (J.join→ square iN (invEq J.joinAssocDirect x))
        eq x = map-compose iM (J.join→ f iN) f (idfun _) x
          ∙ sym (secEq J.joinAssocDirect _)
          ∙ cong (fst J.joinAssocDirect) (Assoc.Maps.natural f f iN x)

      right : Doubled (mid ∘ r)
      right = subst Doubled (sym (funExt λ x → map-compose iM (J.join→ iM f) iM (J.join→ f iN) x
        ∙ map-homotopy (λ _ → refl) (map-compose iM f f iN) x)) right-double

    module On {P Q R S : Type₀}
      (p : J.join N (J.join N N) ≃ P) (q : J.join M (J.join N N) ≃ Q)
      (r₀ : J.join M (J.join M N) ≃ R) (s : J.join M (J.join M M) ≃ S) where
      first-map = fst p ∘ l ∘ invEq q
      middle-map = fst q ∘ mid ∘ invEq r₀
      last-map = fst r₀ ∘ r ∘ invEq s

      α = up first-map
      β = up middle-map ∘∙ D R
      γ = up last-map

      abstract
        αβ : α ∘∙ β ≡ const∙ _ _
        αβ = sym (∘∙-assoc α (up middle-map) (D R))
          ∙ cong (_∘∙ D R) (compose first-map middle-map
            ∙ cong up (funExt λ x → cong (fst p ∘ l) (retEq q (mid (invEq r₀ x)))))
          ∙ through (invEq r₀) (l ∘ mid) (fst p) left

        βγ : β ∘∙ γ ≡ const∙ _ _
        βγ = ∘∙-assoc (up middle-map) (D R) γ
          ∙ cong (up middle-map ∘∙_) (sym (natural last-map))
          ∙ sym (∘∙-assoc (up middle-map) γ (D S))
          ∙ cong (_∘∙ D S) (compose middle-map last-map
            ∙ cong up (funExt λ x → cong (fst q ∘ mid) (retEq r₀ (r (invEq s x)))))
          ∙ through (invEq s) (mid ∘ r) (fst q) right

module JoinLetters where
  -- Each letter in the threefold join is a suspension of the original
  -- map, up to freely changing the coordinates on the two spheres.
  open import SyntheticGeometry.BS3.Polar.JoinMaps using (map-compose; map-equiv)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  open JoinDouble using (up; D)

  private
    variable X Y A B : Type₀

  record Model {X Y A B : Type₀} (f : X → Y) (g : A → B) : Type₀ where
    constructor model
    field
      src : X ≃ A
      tgt : Y ≃ B
      law : (x : X) → fst tgt (f x) ≡ g (fst src x)

  open Model

  powers : (n : ℕ) → X ≃ Y → JJ.Suspⁿ n X ≃ JJ.Suspⁿ n Y
  powers zero e = e
  powers (suc n) e = congSuspEquiv (powers n e)

  private
    abstract
      send : {f : X → Y} {g : A → B} (m : Model f g) (k : ℕ) (u : JJ.Suspⁿ k X) →
        fst (powers k (tgt m)) (JJ.up k f u) ≡ JJ.up k g (fst (powers k (src m)) u)
      send m zero = law m
      send m (suc k) north = refl
      send m (suc k) south = refl
      send m (suc k) (merid u i) j = merid (send m k u j) i

  right : (k : ℕ) {f : X → Y} {g : A → B} (m : Model f g) →
    Model (J.join→ (idfun (S₊ k)) f) (JJ.up (suc k) g)
  right {X} {Y} k {f = f} m =
    model (compEquiv (JJ.left k X) (powers (suc k) (src m)))
          (compEquiv (JJ.left k Y) (powers (suc k) (tgt m)))
          (λ x → cong (fst (powers (suc k) (tgt m))) (JJ.natural-left k f x)
             ∙ send m (suc k) _)

  left : (k : ℕ) {U : Type₀} (e : U ≃ S₊ k) (f : X → Y) →
    Model (J.join→ f (idfun U)) (JJ.up (suc k) f)
  left {X} {Y} k e f = model
    (compEquiv (map-equiv (idEquiv X) e) (JJ.chart k X))
    (compEquiv (map-equiv (idEquiv Y) e) (JJ.chart k Y))
    (λ x → cong (fst (JJ.chart k Y))
      (map-compose f (idfun _) (idfun _) (fst e) x
        ∙ sym (map-compose (idfun _) (fst e) f (idfun _) x))
      ∙ JJ.natural k f _)

  change : {U V : Type₀} (f : X → Y) {g : A → B} (m : Model f g)
    (d : X ≃ U) (t : Y ≃ V) → Model (fst t ∘ f ∘ invEq d) g
  change f m d t = model (compEquiv (invEquiv d) (src m)) (compEquiv (invEquiv t) (tgt m))
    (λ x → cong (fst (tgt m)) (retEq t (f (invEq d x))) ∙ law m (invEq d x))

  module At (f : S₊ 8 → S₊ 5) where
    private
      M = S₊ 8
      N = S₊ 5
      iM = idfun M
      iN = idfun N
      nn = isoToEquiv (IsoSphereJoin 5 5)
      mn = isoToEquiv (IsoSphereJoin 8 5)
      mm = isoToEquiv (IsoSphereJoin 8 8)
      p = compEquiv (map-equiv (idEquiv N) nn) (isoToEquiv (IsoSphereJoin 5 11))
      q = compEquiv (map-equiv (idEquiv M) nn) (isoToEquiv (IsoSphereJoin 8 11))
      r₀ = compEquiv (map-equiv (idEquiv M) mn) (isoToEquiv (IsoSphereJoin 8 14))
      s = compEquiv (map-equiv (idEquiv M) mm) (isoToEquiv (IsoSphereJoin 8 17))
      module T = JoinPair.At f
      module V = T.On p q r₀ s
    open V public using (first-map; middle-map; last-map; α; β; γ; αβ; βγ)
    a : Model first-map (JJ.up 12 f)
    a = change T.l (left 11 nn f) q p
    b : Model middle-map (JJ.up 15 f)
    b = change T.mid (right 8 (left 5 (idEquiv _) f)) r₀ q
    c : Model last-map (JJ.up 18 f)
    c = change T.r (right 8 (right 8 (model (idEquiv _) (idEquiv _) (λ _ → refl)))) s r₀

module JoinOrder where
  open import Cubical.Foundations.GroupoidLaws using (lUnit)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Susp using (suspFun∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π'; ∙Π)
  open import Cubical.Homotopy.Loopspace using (Ω→)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open JoinDouble using (D; up; compose)
  open JoinLetters using (Model; model; module At)
  open import SuspendedClasses using (normalize)
  import StemSeven.EtaPre as Pre
  open import StemSeven.TorsionTransfer using (module Torsion)
  open ST using (∣_∣₂)
  open IsGroupHom
  open Model

  Exact : (G : Group₀) → fst G → Type₀
  Exact G x = (pos 3 ℤ[ G ]· x ≡ GroupStr.1g (snd G)) × (¬ (x ≡ GroupStr.1g (snd G)))

  module Pass (u v : ℕ) where
    private
      n = suc u
      m = suc v
    private
      X = S₊ n
      Y = S₊ m
      X∙ = S₊∙ (suc (suc n))
      Y∙ = S₊∙ (suc (suc m))
      module Fold (A : Type₀) where
        private
          P = Susp∙ (Susp A)
        unit : (x : Susp A) → fst (Ω→ (idfun∙ P)) (toSusp (Susp∙ A) x) ≡ toSusp (Susp∙ A) x
        unit x = doubleCompPath≡compPath refl _ refl ∙ sym (lUnit _) ∙ sym (rUnit _)

      send : (f g : X → Y) → Model f g → GroupHom (π'Gr (suc n) Y∙) (π'Gr (suc n) Y∙)
      send f g t = compGroupHom (Pre.With.At.by (suspFun∙ (invEq (src t))) Y∙)
        (π'∘∙Hom (suc n) (up (fst (tgt t))))

      abstract
        value : (f g : X → Y) (t : Model f g) → fst (send f g t) ∣ up f ∣₂ ≡ ∣ up g ∣₂
        value f g t = cong ∣_∣₂ (cong (up (fst (tgt t)) ∘∙_)
          (cong (up f ∘∙_) (sym (normalize n (suspFun∙ (invEq (src t))))) ∙ compose f (invEq (src t)))
          ∙ compose (fst (tgt t)) (f ∘ invEq (src t))
          ∙ cong up (funExt λ x → law t (invEq (src t) x) ∙ cong g (secEq (src t) x)))

        reverse : (f g : X → Y) → Model f g → Model g f
        reverse f g t = model (invEquiv (src t)) (invEquiv (tgt t)) (λ x →
          cong (invEq (tgt t)) (sym (cong g (secEq (src t) x)) ∙ sym (law t _))
          ∙ retEq (tgt t) _)

        double : D X ≡ ∙Π {n = suc (suc n)} (idfun∙ X∙) (idfun∙ X∙)
        double = ΣPathP (funExt eq , refl)
          where
          eq : (x : typ X∙) → fst (D X) x ≡ fst (∙Π {n = suc (suc n)} (idfun∙ X∙) (idfun∙ X∙)) x
          eq north = refl
          eq south = refl
          eq (merid u i) j = cong₂ _∙_ (sym (Fold.unit X u)) (sym (Fold.unit X u)) j i

    G = π'Gr (suc n) Y∙
    private module M = GroupStr (snd G)
    abstract
      change : (f g : X → Y) → Model f g → Exact G ∣ up g ∣₂ → Exact G ∣ up f ∣₂
      change f g t (p , q) =
        let w = reverse f g t
            h = send g f w in
        (cong (pos 3 ℤ[ G ]·_) (sym (value g f w)) ∙ sym (homPresℤ· h ∣ up g ∣₂ (pos 3))
          ∙ cong (fst h) p ∙ pres1 (snd h)) ,
        λ z → q (sym (value f g t) ∙ cong (fst (send f g t)) z ∙ pres1 (snd (send f g t)))

      twice : (f : X → Y) → ∣ up f ∘∙ D X ∣₂ ≡ ∣ up f ∣₂ M.· ∣ up f ∣₂
      twice f = cong (fst h) (cong ∣_∣₂ double)
        ∙ pres· (snd h) ∣ idfun∙ X∙ ∣₂ ∣ idfun∙ X∙ ∣₂
        ∙ cong₂ M._·_ (cong ∣_∣₂ (∘∙-idˡ (up f))) (cong ∣_∣₂ (∘∙-idˡ (up f)))
        where
        h : GroupHom (π'Gr (suc n) X∙) G
        h = π'∘∙Hom (suc n) (up f)

      doubled : (f : X → Y) → Exact G ∣ up f ∣₂ → Exact G ∣ up f ∘∙ D X ∣₂
      doubled f (p , q) = subst (Exact G) (sym (twice f)) (aux ∣ up f ∣₂ p q)
        where
        aux : (x : fst G) → (pos 3 ℤ[ G ]· x ≡ M.1g) → ¬ (x ≡ M.1g) → Exact G (x M.· x)
        aux x e nz = (pres· (snd (Torsion.scale G (π'-comm n {A = Y∙}) 3)) x x
          ∙ cong₂ M._·_ e e ∙ M.·IdR _) ,
          λ z → nz (sym (M.·IdR x) ∙ cong (x M.·_) (sym z ∙ cong (x M.·_) (sym (M.·IdR x))) ∙ e)

-- Consecutive representatives of the third stem at the prime three.
-- Both composites come equipped with paths, and no truncated witness
-- is used in their construction.
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open JoinOrder using (Exact; module Pass)
import LiteralRise
import BetaOne as B
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
import HigherStems.Toda as Toda
open IsGroupHom

private
  module T = Stem 3
  module L = LiteralRise.From 7 (S₊∙ 5)
  f = B.α₁ 0
  module F = JoinLetters.At (fst f)

  abstract
    stable : (k : ℕ) → Exact (T.G k) (fst (fst (T.stabilize k)) ∣ f ∣₂)
    stable k = let e = fst (T.stabilize k)
                   h = GroupEquiv→GroupHom (T.stabilize k)
                   in (sym (homPresℤ· h ∣ f ∣₂ (pos 3)) ∙ cong (fst e) (B.three 0) ∙ pres1 (snd h)) ,
      λ p → B.nonzero 0 (sym (retEq e _) ∙ cong (invEq e) (p ∙ sym (pres1 (snd h))) ∙ retEq e _)

open F public using (α; β; γ; αβ; βγ)

abstract
  first : Exact (T.G 14) ∣ α ∣₂
  first = Pass.change 19 16 F.first-map (JJ.up 12 (fst f)) F.a
    (subst (Exact (T.G 14)) (sym (L.compare 14 f)) (stable 14))

  middle : Exact (T.G 17) ∣ β ∣₂
  middle = Pass.doubled 22 19 F.middle-map
    (Pass.change 22 19 F.middle-map (JJ.up 15 (fst f)) F.b
      (subst (Exact (T.G 17)) (sym (L.compare 17 f)) (stable 17)))

  last : Exact (T.G 20) ∣ γ ∣₂
  last = Pass.change 25 22 F.last-map (JJ.up 18 (fst f)) F.c
    (subst (Exact (T.G 20)) (sym (L.compare 20 f)) (stable 20))

-- A map in the triple bracket and a literal test map in stem thirteen.
-- No identification with a marked beta element is needed for the period.
module Bracket = Toda.Bracket α β γ

triple : S₊∙ 29 →∙ S₊∙ 19
triple = Bracket.representative αβ βγ

member : Bracket.Member ∣ triple ∣₂
member = snd (Bracket.from-choices (αβ , βγ))

test : S₊∙ 32 →∙ S₊∙ 19
test = triple ∘∙ B.α₁ 24

abstract
  test-period : pos 3 ℤ[ π'Gr 31 (S₊∙ 19) ]· ∣ test ∣₂ ≡ 1π' 32
  test-period = sym (homPresℤ· (π'∘∙Hom 31 triple) ∣ B.α₁ 24 ∣₂ (pos 3))
    ∙ cong (fst (π'∘∙Hom 31 triple)) (B.three 24)
    ∙ pres1 (snd (π'∘∙Hom 31 triple))
