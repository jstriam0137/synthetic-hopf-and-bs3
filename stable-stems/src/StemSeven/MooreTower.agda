{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreTower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound
open import StemSeven.CircleExponents using (Exponent)

private
  module MooreExcision where
    -- For highly connected inclusions, an exponent on the next quotient
    -- lifts that multiple of every class to the preceding stage. Hence a
    -- three-label bound can be propagated without any choices of lifts.
    import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
    open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToIsEquiv)
    open import Cubical.Data.Nat using (ℕ; _·_)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import HopfKernel.AttachmentKernel using (post-surjective)
    open import StemThree.TwoPrimaryReadout using (multiply)

    Small : ℕ → Pointed₀ → Type₀
    Small d A = ImageBound 3 (pos d ℤ[ π'Gr 8 A ]·_)

    module On {A B : Type₀} (i : A → B) (ca : isConnected 6 A) (ci : isConnectedFun 7 i) where
      abstract
        connected : isConnected 6 B
        connected = isOfHLevelRetractFromIso 0 (invIso
          (connectedTruncIso 6 i (isConnectedFunSubtr 6 1 i ci))) ca

      private
        module BM = BlakersMassey□ (λ (_ : A) → tt) i 5 6
          (isConnected→isConnectedFun _ ca) ci

        module At (a : A) where
          U : Pointed₀
          U = A , a
          V : Pointed₀
          V = B , i a
          G = π'Gr 8 U
          H = π'Gr 8 V
          bottom : V →∙ P.cofib∙ i
          bottom = P.inr , sym (P.push a)
          module Q = π'LES bottom

          reindex : Iso (Σ (Unit × B) BM.PushoutPath×) (typ Q.fib)
          Iso.fun reindex ((tt , x) , p) = x , sym p
          Iso.inv reindex (x , p) = (tt , x) , sym p
          Iso.sec reindex _ = refl
          Iso.ret reindex _ = refl

          rim : U →∙ Q.fib
          rim = Iso.fun reindex ∘ BM.toPullback , refl
          R = π'∘∙Hom 8 rim
          into = Q.fib→A 8
          up : GroupHom G H
          up = π'∘∙Hom 8 (i , refl)

          abstract
            cover : isSurjective R
            cover = post-surjective 8 rim (isConnectedFunSubtr 10 1 _
              (isConnectedComp _ _ 11 (isEquiv→isConnected _ (isoToIsEquiv reindex) _)
                BM.isConnected-toPullback))

            natural : (x : fst G) → fst up x ≡ fst into (fst R x)
            natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
              cong ST.∣_∣₂ (cong (_∘∙ f) (show-map)
                ∙ ∘∙-assoc (fst , refl) rim f)
              where
              show-map : (i , refl) ≡ ((fst , refl) ∘∙ rim)
              show-map = Cubical.Data.Sigma.ΣPathP (refl ,
                Cubical.Foundations.GroupoidLaws.rUnit refl)

            exact : (x : fst H) → isInKer (Q.A→B 8) x → isInIm up x
            exact x p = T.rec T.squash₁ (λ { (y , q) → T.map
              (λ { (z , r) → z , natural z ∙ cong (fst into) r ∙ q }) (cover y) })
              (Q.Ker-A→B⊂Im-fib→A 8 x p)

            raise : (d k : ℕ) → Small d U → Exponent k (π'Gr 8 (P.cofib∙ i)) → Small (d · k) V
            raise d k low high = image-via (pos (d · k) ℤ[ H ]·_)
              (fst up ∘ (pos d ℤ[ G ]·_))
              (λ x → T.map (λ { (y , p) → y , homPresℤ· up y (pos d)
                 ∙ cong (pos d ℤ[ H ]·_) p ∙ sym (multiply H x d k) })
                (exact _ (homPresℤ· (Q.A→B 8) x (pos k) ∙ high _)))
              (image-postcompose (pos d ℤ[ G ]·_) (fst up) low)

      abstract
        carry : (a : A) (b : B) (d k : ℕ) → Small d (A , a) →
          Exponent k (π'Gr 8 (P.cofib∙ i)) → Small (d · k) (B , b)
        carry a b d k low high = Tr.rec (isPropImageBound 3 (pos (d · k) ℤ[ π'Gr 8 (B , b) ]·_))
          (λ p → subst (λ v → Small (d · k) (B , v)) p (At.raise a d k low high))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 4 connected) (i a) b))

-- Three successive pairs of cells. Unpointed retractions suffice
-- for each quotient. Only the last pair uses an attachment degree.
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.MooreColumns using (Third; six; eight)
open import StemSeven.MooreTop using (Degree; top)
open MooreExcision using (Small; module On)
open import StemSeven.MooreLow using (send)

Retract : Type₀ → Type₀ → Type₀
Retract A B = Σ[ f ∈ (A → B) ] Σ[ g ∈ (B → A) ] ((x : A) → g (f x) ≡ x)

private
  module R (A B : Pointed₀) (r : Retract (typ A) (typ B)) (conn : isConnected 2 (typ B)) where
    f = fst r
    g = fst (snd r)
    h = snd (snd r)
    V : Pointed₀
    V = typ B , f (pt A)
    F : A →∙ V
    F = f , refl
    G : V →∙ A
    G = g , h (pt A)
    down = π'∘∙Hom 8 G
    up = π'∘∙Hom 8 F
    back : G ∘∙ F ≡ idfun∙ A
    back = ΣPathP (funExt h , (sym (lUnit (h (pt A))) ◁ λ i j → h (pt A) (i ∨ j)))

    abstract
      onto : isSurjective down
      onto = ST.elim (λ _ → isProp→isSet T.squash₁) λ u → T.∣ fst up ST.∣ u ∣₂ ,
        cong ST.∣_∣₂ (sym (∘∙-assoc G F u) ∙ cong (_∘∙ u) back ∙ ∘∙-idʳ u) ∣₁

      small : (n : ℕ) → Small n B → Small n A
      small n b = image-via (pos n ℤ[ π'Gr 8 A ]·_)
        (fst down ∘ (pos n ℤ[ π'Gr 8 V ]·_))
        (λ x → T.map (λ { (v , p) → v , homPresℤ· down v (pos n)
          ∙ cong (pos n ℤ[ π'Gr 8 A ]·_) p }) (onto x))
        (image-postcompose (pos n ℤ[ π'Gr 8 V ]·_) (fst down)
          (Tr.rec (isPropImageBound 3 (pos n ℤ[ π'Gr 8 V ]·_))
            (λ p → subst (λ x → Small n (typ B , x)) p b)
            (fst (isConnectedPath 1 conn (pt B) (pt V)))))

      exponent : (n : ℕ) → Exponent n (π'Gr 8 B) → Exponent n (π'Gr 8 A)
      exponent n b x = send n down
        (Tr.rec (isPropΠ (λ _ → ST.squash₂ _ _))
          (λ p → subst (λ z → Exponent n (π'Gr 8 (typ B , z))) p b)
          (fst (isConnectedPath 1 conn (pt B) (pt V)))) x (onto x)

  cone : (n : ℕ) (f : S₊ (suc n) → S₊ (suc n)) → isConnected (suc (suc n)) (P.cofib f)
  cone n f = isConnectedCofib n (isConnectedFunCancel' f (λ _ → tt) (suc n)
    (isConnected→isConnectedFun _ (sphereConnected (suc n)))
    (isConnected→isConnectedFun _ (isConnectedSubtr (suc n) 1 (sphereConnected (suc n)))))

record Tower : Type₁ where
  field
    A B C : Pointed₀
    i : typ A → typ B
    j : typ B → typ C
    ci : isConnectedFun 7 i
    cj : isConnectedFun 7 j
    u : S₊ 5 → S₊ 5
    v : S₊ 7 → S₊ 7
    w : S₊∙ 9 →∙ S₊∙ 9
    degree : Degree w 5
    first : Retract (typ A) (P.cofib u)
    next : Retract (P.cofib i) (P.cofib v)
    last : Retract (P.cofib j) (P.cofib (fst w))

module From (t : Tower) where
  open Tower t
  private
    ca : isConnected 6 (typ A)
    ca = isConnectedRetract 6 (fst first) (fst (snd first)) (snd (snd first)) (cone 4 u)
    module I = On i ca ci
    module J' = On j I.connected cj
    before : Exponent 4 (π'Gr 8 (P.cofib∙ i))
    before = R.exponent (P.cofib∙ i) (P.cofib∙ v) next
      (isConnectedSubtr 2 6 (cone 6 v)) 4 (eight v)
    after : Exponent 5 (π'Gr 8 (P.cofib∙ j))
    after = R.exponent (P.cofib∙ j) (P.cofib∙ (fst w)) last
      (isConnectedSubtr 2 8 (cone 8 (fst w))) 5 (top w 5 degree)

  abstract
    connected : isConnected 6 (typ C)
    connected = J'.connected

    bound : (q : Map) (s : Chart q) → EtaOnto → Third → Small 320 C
    bound q s eta b = J'.carry (pt B) (pt C) 64 5
      (I.carry (pt A) (pt B) 16 4
        (R.small A (P.cofib∙ u) first (isConnectedSubtr 2 4 (cone 4 u))
          16 (six q s eta b u)) before) after
