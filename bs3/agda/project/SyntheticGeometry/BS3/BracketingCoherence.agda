{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.BracketingCoherence where

-- Every comparison is evaluated on the complete based composable
-- string, with its vertices free to vary.  Its normalized comparison
-- space is contractible, and therefore has fillers in every finite
-- dimension.  The inductive identities below are ordinary fibrant
-- identities, explicitly equivalent to cubical paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base
open import Cubical.Data.Sigma
import Cubical.Data.Equality.Base as E
import Cubical.Data.Equality.Conversion as EC
open import SyntheticGeometry.BS3.BracketingPaths public
  using (Tree; leaf; branch; _•_; Route; stay; rotate; before; after; back; then-move)
import SyntheticGeometry.BS3.BracketingPaths as Paths
open import SyntheticGeometry.BS3.PathChains using (Boundaries; fill-boundaries)

private
  variable ℓ ℓ' : Level
  ap₂ : {A : Type ℓ} {B : Type ℓ'} {C : Type (ℓ-max ℓ ℓ')}
    (f : A → B → C) {a b : A} {c d : B}
    → a E.≡ b → c E.≡ d → f a c E.≡ f b d
  ap₂ f E.refl E.refl = E.refl

module At {X : Type ℓ} (x : X) where
  String : Type ℓ
  String = Σ (ℕ → X) (λ v → (x E.≡ v zero) × ((i : ℕ) → v i E.≡ v (suc i)))
  identity : String
  identity = (λ _ → x) , E.refl , (λ _ → E.refl)

  private
    Native : Type ℓ
    Native = Σ (ℕ → X) (λ v → (x ≡ v zero) × ((i : ℕ) → v i ≡ v (suc i)))
    prefix : (s : Native) (n : ℕ) → x ≡ s .fst n
    prefix s zero = s .snd .fst
    prefix s (suc n) = prefix s n ∙ s .snd .snd n
    native-contractible : isContr Native
    native-contractible .fst = (λ _ → x) , refl , (λ _ → refl)
    native-contractible .snd s t .fst n = prefix s n t
    native-contractible .snd s t .snd .fst j = s .snd .fst (t ∧ j)
    native-contractible .snd s t .snd .snd n j =
      compPath-filler (prefix s n) (s .snd .snd n) j t
    to-native : String → Native
    to-native s = s .fst , EC.eqToPath (s .snd .fst) , λ n → EC.eqToPath (s .snd .snd n)
    from-native : Native → String
    from-native s = s .fst , EC.pathToEq (s .snd .fst) , λ n → EC.pathToEq (s .snd .snd n)
    native-retraction : (s : String) → from-native (to-native s) ≡ s
    native-retraction s t .fst = s .fst
    native-retraction s t .snd .fst = EC.pathToEq-eqToPath (s .snd .fst) t
    native-retraction s t .snd .snd n = EC.pathToEq-eqToPath (s .snd .snd n) t
    contracted : isContr String
    contracted = isContrRetract to-native from-native native-retraction native-contractible

  string-contractible : isContr String
  string-contractible = identity , isContr→isProp contracted identity

  evaluate : {i j : ℕ} (t : Tree i j) (s : String) → s .fst i E.≡ s .fst j
  evaluate t s = Paths.Reading.evaluate (s .fst) (s .snd .snd) t
  travel : {i j : ℕ} {a b : Tree i j} → Route a b
    → (s : String) → evaluate a s E.≡ evaluate b s
  travel r s = Paths.Reading.travel (s .fst) (s .snd .snd) r

  at-identity : {i j : ℕ} (t : Tree i j) → evaluate t identity E.≡ E.refl
  at-identity (leaf i) = E.refl
  at-identity (branch a b) = ap₂ E._∙_ (at-identity a) (at-identity b)

  private
    rotation-unit : (a b c : x E.≡ x)
      (u : a E.≡ E.refl) (v : b E.≡ E.refl) (w : c E.≡ E.refl)
      → E.sym (E.assoc a b c) E.∙ ap₂ E._∙_ (ap₂ E._∙_ u v) w
        E.≡ ap₂ E._∙_ u (ap₂ E._∙_ v w)
    rotation-unit .E.refl .E.refl .E.refl E.refl E.refl E.refl = E.refl
    before-unit : (a b c : x E.≡ x)
      (u : a E.≡ E.refl) (v : b E.≡ E.refl) (w : c E.≡ E.refl)
      (p : b E.≡ c) → p E.∙ w E.≡ v
      → E.ap (a E.∙_) p E.∙ ap₂ E._∙_ u w E.≡ ap₂ E._∙_ u v
    before-unit a b .b u .w w E.refl E.refl = E.refl
    after-unit : (a b c : x E.≡ x)
      (u : a E.≡ E.refl) (v : b E.≡ E.refl) (w : c E.≡ E.refl)
      (p : a E.≡ b) → p E.∙ v E.≡ u
      → E.ap (E._∙ c) p E.∙ ap₂ E._∙_ v w E.≡ ap₂ E._∙_ u w
    after-unit a .a c .v v w E.refl E.refl = E.refl
    back-unit : {Y : Type ℓ} {a b t : Y} (p : a E.≡ b)
      (v : b E.≡ t) (u : a E.≡ t) → p E.∙ v E.≡ u
      → E.sym p E.∙ u E.≡ v
    back-unit E.refl v u h = E.sym h
    then-unit : {Y : Type ℓ} {a b c t : Y}
      (p : a E.≡ b) (q : b E.≡ c)
      (w : c E.≡ t) (v : b E.≡ t) (u : a E.≡ t)
      → p E.∙ v E.≡ u → q E.∙ w E.≡ v → (p E.∙ q) E.∙ w E.≡ u
    then-unit p q w v u h k = E.assoc p q w E.∙ E.ap (p E.∙_) k E.∙ h
    cancel-to-inverse : {Y : Type ℓ} {a b t : Y}
      (p : a E.≡ b) (v : b E.≡ t) (u : a E.≡ t)
      → p E.∙ v E.≡ u → p E.≡ u E.∙ E.sym v
    cancel-to-inverse E.refl v .v E.refl = E.sym (E.invR v)

  travel-unit : {i j : ℕ} {a b : Tree i j} (r : Route a b)
    → travel r identity E.∙ at-identity b E.≡ at-identity a
  travel-unit (stay a) = E.refl
  travel-unit (rotate a b c) = rotation-unit
    (evaluate a identity) (evaluate b identity) (evaluate c identity)
    (at-identity a) (at-identity b) (at-identity c)
  travel-unit (before a {b} {c} r) = before-unit
    (evaluate a identity) (evaluate b identity) (evaluate c identity)
    (at-identity a) (at-identity b) (at-identity c) (travel r identity) (travel-unit r)
  travel-unit (after {a = a} {b = b} c r) = after-unit
    (evaluate a identity) (evaluate b identity) (evaluate c identity)
    (at-identity a) (at-identity b) (at-identity c) (travel r identity) (travel-unit r)
  travel-unit (back {a = a} {b = b} r) = back-unit
    (travel r identity) (at-identity b) (at-identity a) (travel-unit r)
  travel-unit (then-move {a = a} {b = b} {c = c} p q) = then-unit
    (travel p identity) (travel q identity)
    (at-identity c) (at-identity b) (at-identity a) (travel-unit p) (travel-unit q)

  Normalized : {i j : ℕ} (a b : Tree i j) → Type ℓ
  Normalized a b = Σ ((s : String) → evaluate a s E.≡ evaluate b s)
    (λ f → f identity ≡ at-identity a E.∙ E.sym (at-identity b))

  normal-route : {i j : ℕ} {a b : Tree i j} → Route a b → Normalized a b
  normal-route {a = a} {b = b} r = travel r , EC.eqToPath
    (cancel-to-inverse (travel r identity) (at-identity b) (at-identity a) (travel-unit r))

  comparisons-contractible : {i j : ℕ} (a b : Tree i j) → isContr (Normalized a b)
  comparisons-contractible a b =
    snd (Π-contractDom {B = λ s → evaluate a s E.≡ evaluate b s} string-contractible)
      .equiv-proof (at-identity a E.∙ E.sym (at-identity b))

  parallel-travel : {i j : ℕ} {a b : Tree i j} (d e : Route a b) (s : String)
    → travel d s ≡ travel e s
  parallel-travel {a = a} {b = b} d e s = cong (λ k → k .fst s)
    (isContr→isProp (comparisons-contractible a b) (normal-route d) (normal-route e))

  higher-fill : {i j : ℕ} (a b : Tree i j) (depth : ℕ)
    → Boundaries depth (Normalized a b)
  higher-fill a b depth = fill-boundaries depth (comparisons-contractible a b)

parallel-routes : {X : Type ℓ} (v : ℕ → X) (edge : (i : ℕ) → v i E.≡ v (suc i))
  {i j : ℕ} {a b : Tree i j} (d e : Route a b)
  → Paths.Reading.travel-path v edge d ≡ Paths.Reading.travel-path v edge e
parallel-routes v edge d e = cong (λ p → cong EC.eqToPath (EC.eqToPath p))
  (At.parallel-travel (v zero) d e (v , E.refl , edge))

loop-composites : {X : Type ℓ} (x : X) (inputs : ℕ → x ≡ x)
  {i j : ℕ} {a b : Tree i j} (d e : Route a b)
  → Paths.Reading.travel-path (λ _ → x) (λ n → EC.pathToEq (inputs n)) d
    ≡ Paths.Reading.travel-path (λ _ → x) (λ n → EC.pathToEq (inputs n)) e
loop-composites x inputs = parallel-routes (λ _ → x) (λ n → EC.pathToEq (inputs n))
